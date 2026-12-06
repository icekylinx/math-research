import NativeClockQueries
import NativeOldFibers

/-! A single DFS supplies the integer Euler offsets of an old root. The
cursor returned by the left subtree starts the right subtree, so a leaf
never recomputes the size of any left sibling. The same traversal can
write the already numbered marks directly into the old role stream. -/
namespace UndirectedSSSP.NativeClockOffsets

open MarkTree (Site)
open NativeClockLCA (size offset)
open NativeOldFibers (leaves Marks)
open NativeOldRegistration (base)
open NativeClockQueries (encode)
open NativeRoles (Address)
open scoped NNReal

structure Pass (σ : Type*) where
  value : σ
  next : Nat
  visits : Nat
  callbacks : Nat

/-- Entry, middle, and final events take one Euler position at each fork.
At a leaf its sole event supplies the callback's integer position. -/
def walk {σ : Type*} : (g : MarkTree.Tree ℝ) → (Site g → Nat → σ → σ) → Nat → σ → Pass σ
  | .vertex m, emit, at_, acc => ⟨emit (.vertex m) at_ acc,at_+1,1,1⟩
  | .join l _ r, emit, at_, acc =>
    let left := walk l (fun x k s => emit (.left x) k s) (at_+1) acc
    let right := walk r (fun x k s => emit (.right x) k s) (left.next+1) left.value
    ⟨right.value,right.next+1,left.visits+right.visits+1,left.callbacks+right.callbacks⟩

theorem next_exact (g : MarkTree.Tree ℝ) (emit : Site g → Nat → σ → σ) (start : Nat) (acc : σ) :
    (walk g emit start acc).next = start + size g := by
  induction g generalizing start acc with
  | vertex => rfl
  | join l w r il ir =>
    simp only [walk,il,ir,size]
    omega

theorem walk_counts (g : MarkTree.Tree ℝ) (emit : Site g → Nat → σ → σ) (start : Nat) (acc : σ) :
    (walk g emit start acc).callbacks = OrderedCuts.rank.lpack g ∧
      (walk g emit start acc).visits+1 = 2 * OrderedCuts.rank.lpack g := by
  induction g generalizing start acc with
  | vertex => exact ⟨rfl,rfl⟩
  | join l w r il ir =>
    let left := walk l (fun x k s => emit (.left x) k s) (start+1) acc
    let right := walk r (fun x k s => emit (.right x) k s) (left.next+1) left.value
    obtain ⟨lc,lv⟩ := il (fun x k s => emit (.left x) k s) (start+1) acc
    obtain ⟨rc,rv⟩ := ir (fun x k s => emit (.right x) k s) (left.next+1) left.value
    change left.callbacks = _ at lc
    change left.visits+1 = _ at lv
    change right.callbacks = _ at rc
    change right.visits+1 = _ at rv
    change left.callbacks+right.callbacks = _ ∧ left.visits+right.visits+1+1 = _
    simp only [OrderedCuts.rank.lpack,Nat.mul_add,lc,rc,true_and]
    omega

theorem walk_exact (g : MarkTree.Tree ℝ) (emit : Site g → Nat → σ → σ) (start : Nat) (acc : σ) :
    (walk g emit start acc).value = (leaves g).foldl (fun s x => emit x (start+offset x) s) acc := by
  induction g generalizing start acc with
  | vertex => simp [walk,leaves,offset]
  | join l w r il ir =>
    simp only [walk,leaves,List.foldl_append,List.foldl_map,ir,next_exact,il,offset]
    congr 1 <;> first
      | (funext s x; congr 1; omega)
      | (congr 1; funext s x; congr 1; omega)

def offsets (g : MarkTree.Tree ℝ) : List Nat :=
  (walk g (fun _ k ks => k::ks) 0 []).value.reverse

/-- Emit the entire leaf-offset vector in DFS order, including a singleton
root. The implementation only increments its threaded cursor. -/
theorem offsets_exact (g : MarkTree.Tree ℝ) : offsets g = (leaves g).map offset := by
  simp [offsets,walk_exact]

abbrev Keyed (n : Nat) := Address n × (Nat × Nat)

def rootRows {n : Nat} {trees : Nat → MarkTree.Tree ℝ} (marks : Marks n trees) (i : Nat) : List (Keyed n) :=
  (walk (trees i) (fun x k rows =>
    (marks i x).foldl (fun out a => (base a,i,k)::out) rows) 0 []).value.reverse

private theorem collect (xs : List α) (items : α → List β) (key : α → β → γ) (acc : List γ) :
    xs.foldl (fun rows x => (items x).foldl (fun out a => key x a :: out) rows) acc =
      (xs.flatMap (fun x => (items x).map (key x))).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons,List.reverse_append,List.append_assoc,List.foldl_flip_cons_eq_append]

/-- The role ID and root number at every emitted occurrence agree with
the old fiber compiler. Mark multiplicities and per-leaf order are exact. -/
theorem rootRows_exact {n : Nat} {trees : Nat → MarkTree.Tree ℝ} (marks : Marks n trees) (i : Nat) :
    rootRows marks i = (NativeOldFibers.atRoot marks i).map (fun e => (e.1,encode e.2)) := by
  unfold rootRows
  rw [walk_exact]
  simp only [Nat.zero_add]
  rw [collect]
  simp only [List.append_nil,List.reverse_reverse,NativeOldFibers.atRoot,List.map_flatMap,List.map_map,Function.comp_def,encode]

theorem rootRows_count {n : Nat} {trees : Nat → MarkTree.Tree ℝ} (marks : Marks n trees) (i : Nat) :
    (rootRows marks i).length = ((leaves (trees i)).map (fun x => (marks i x).length)).sum := by
  simp [rootRows_exact,NativeOldFibers.atRoot,List.length_flatMap]

variable {n : Nat} {trees : Nat → MarkTree.Tree ℝ}

def emitted (count : Nat) (marks : Marks n trees) : List (Keyed n) :=
  (List.range count).flatMap (rootRows marks)

theorem emitted_exact (count : Nat) (marks : Marks n trees) :
    emitted count marks = (NativeOldFibers.emitted count marks).map (fun e => (e.1,encode e.2)) := by
  simp only [emitted,NativeOldFibers.emitted,List.map_flatMap]
  exact congrArg (fun f => (List.range count).flatMap f) (funext (rootRows_exact marks))

def buckets (count : Nat) (marks : Marks n trees) : Vector (Array (Nat × Nat)) (8*n) :=
  (BusinessIndex.bucketed (fun row : Keyed n => some row.1.index) (emitted count marks)).map
    (fun rows => (rows.map Prod.snd).toArray)

theorem bucket_exact (count : Nat) (marks : Marks n trees) (a : Address n) :
    (buckets count marks).get a.index = (NativeOldFibers.fiber count marks a).map encode := by
  let physical := BusinessIndex.bucketed (fun e : NativeOldFibers.Entry n trees => some e.1.index)
    (NativeOldFibers.emitted count marks)
  let numbered := BusinessIndex.bucketed (fun e : Keyed n => some e.1.index) (emitted count marks)
  have old : NativeOldFibers.fiber count marks a = ((physical.get a.index).map Prod.snd).toArray :=
    Vector.getElem_map _ _
  have fresh : (buckets count marks).get a.index = ((numbered.get a.index).map Prod.snd).toArray :=
    Vector.getElem_map _ _
  rw [old,fresh]
  simp only [physical,numbered,BusinessIndex.bucketed_at,emitted_exact,List.filter_map,List.map_map,
    Function.comp_def,List.map_toArray]

private def read (bucket : Array (Nat × Nat)) (fallback : Nat × Nat) (i : Nat) : Nat × Nat :=
  if has : 0 < bucket.size then bucket[min i (bucket.size-1)]'(by omega) else fallback

/-- Compile the normal finite copied-slot address table directly from the
emitted cursor offsets, with the old decoder's saturation for padded slots. -/
def pointers (count : Nat) (marks : Marks n trees) (fallback : OrderedCuts.Location trees) (slots : Nat) :
    Vector (Vector (Nat × Nat) slots) (8*n) :=
  let catalog := buckets count marks
  let missing := encode fallback
  Vector.ofFn (fun a => Vector.ofFn (fun i => read (catalog.get a) missing i.val))

theorem pointers_read (count : Nat) (marks : Marks n trees) (fallback : OrderedCuts.Location trees) (c : Nat)
    (bound : ∀ a, (NativeOldFibers.fiber count marks a).size ≤ c+1) (a : Address n) (slot : Fin (c+1)) :
    ((pointers count marks fallback (c+1)).get a.index).get slot =
      encode ((NativeOldFibers.fibers count marks fallback c bound).location a slot) := by
  let cells := NativeOldFibers.fiber count marks a
  have row : (pointers count marks fallback (c+1)).get a.index =
      Vector.ofFn (fun i : Fin (c+1) => read ((buckets count marks).get a.index) (encode fallback) i.val) :=
    Vector.getElem_ofFn _
  rw [row,show (Vector.ofFn (fun i : Fin (c+1) => read ((buckets count marks).get a.index)
    (encode fallback) i.val)).get slot = read ((buckets count marks).get a.index) (encode fallback) slot.val
    from Vector.getElem_ofFn _,bucket_exact]
  change read (cells.map encode) (encode fallback) slot.val =
      encode (if has : 0 < cells.size then cells[min slot.val (cells.size-1)]'(by omega) else fallback)
  by_cases has : 0 < cells.size
  · simp [read,has]
  · simp [read,has]

private theorem fits (count : Nat) (marks : Marks n trees) (fallback : OrderedCuts.Location trees) (c : Nat)
    (bound : ∀ a, (NativeOldFibers.fiber count marks a).size ≤ c+1) (small : fallback.tree < count)
    (a : Address n) (slot : Fin (c+1)) :
    ((NativeOldFibers.fibers count marks fallback c bound).location a slot).tree < count := by
  let cells := NativeOldFibers.fiber count marks a
  change (if has : 0 < cells.size then cells[min slot.val (cells.size-1)]'(by omega) else fallback).tree < count
  split
  · rename_i has
    let i := min slot.val (cells.size-1)
    have valid : i < cells.size := by dsimp [i]; omega
    have mem : cells[i] ∈ cells.toList := List.mem_iff_getElem.mpr ⟨i,by simpa using valid,rfl⟩
    obtain ⟨j,hj,_,_,_,_,eq⟩ := (NativeOldFibers.fiber_exact count marks a _).mp mem
    change cells[i].tree < count
    rw [eq]
    exact hj
  · exact small

/-- The executed DFS and stable direct-address buckets feed all numbered
operation tests. The final physical registration agrees with the old
recursive implementation, including each original ID and each copy slot. -/
theorem register_exact {m b : Nat} {edges : NativeRoles.Edges n m}
    (count : Nat) (marks : Marks n trees) (fallback : OrderedCuts.Location trees) (c : Nat)
    (bound : ∀ a, (NativeOldFibers.fiber count marks a).size ≤ c+1) (small : fallback.tree < count)
    (ε : ℝ) (factor : ℝ≥0) (cache : NativeRoles.Table n b) (layout : NativeCopiedRows.Placement n (c+1)) :
    NativeCopiedRows.register (NativeRoles.operations edges cache factor) layout
      (NativeClockQueries.permits (NativeClockQueries.makeBank (fun j : Fin count => trees j.val))
        (pointers count marks fallback (c+1)) ε factor cache) =
    NativeCopiedRows.register (NativeRoles.operations edges cache factor) layout
      (NativeOldRegistration.permits (NativeOldFibers.fibers count marks fallback c bound) ε factor cache) := by
  let F := NativeOldFibers.fibers count marks fallback c bound
  have same (row : NativeCopiedRows.Registered edges (c+1)) :
      NativeClockQueries.permits (NativeClockQueries.makeBank (fun j : Fin count => trees j.val))
        (pointers count marks fallback (c+1)) ε factor cache row =
      NativeOldRegistration.permits F ε factor cache row := by
    unfold NativeClockQueries.permits NativeOldRegistration.permits
    rw [pointers_read count marks fallback c bound,pointers_read count marks fallback c bound]
    exact NativeClockQueries.forestFee_exact count _ _ _ (fits count marks fallback c bound small _ _)
  rw [funext same]

end UndirectedSSSP.NativeClockOffsets
