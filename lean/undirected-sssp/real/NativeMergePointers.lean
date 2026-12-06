import NativeMergeLCA

/-! Thread one integer cursor through the named merge tree. The leaf's
original integer ID is read at the leaf itself. All roots may append to
one list and scatter into one shared address array. -/
namespace UndirectedSSSP.NativeMergePointers
open NativeMergeHierarchy (Tree)
open NativeMergeLCA (shape name)
open NativeClockLCA (size offset)
open MarkTree (Site)
variable {n : Nat} {I A : Type*}

structure Pass (n : Nat) where
  next : Nat
  entries : List (Fin n × Nat)
  visits : Nat

def walk : Tree n I Nat → Nat → List (Fin n × Nat) → Pass n
  | .leaf x,start,tail => ⟨start+1,(x,start)::tail,1⟩
  | .join l _ r,start,tail =>
    let left := walk l (start+1) tail
    let right := walk r (left.next+1) left.entries
    ⟨right.next+1,right.entries,left.visits+right.visits+1⟩

theorem next (t : Tree n I Nat) (start : Nat) (tail : List (Fin n × Nat)) :
    (walk t start tail).next=start+size (shape t) := by
  induction t generalizing start tail with
  | leaf => rfl
  | join l e r il ir => simp only [walk,il,ir,shape,size]; omega

theorem visits (t : Tree n I Nat) (start : Nat) (tail : List (Fin n × Nat)) :
    (walk t start tail).visits+1=2*t.leaves.length := by
  induction t generalizing start tail with
  | leaf => rfl
  | join l e r il ir =>
    have left := il (start+1) tail
    have right := ir ((walk l (start+1) tail).next+1) (walk l (start+1) tail).entries
    simp only [walk,Tree.leaves,List.length_append,Nat.mul_add]
    omega

theorem entries (t : Tree n I Nat) (start : Nat) (tail : List (Fin n × Nat)) (x : Fin n) (at_ : Nat) :
    (x,at_)∈(walk t start tail).entries ↔
      (∃ u : Site (shape t),name t u=x ∧ start+offset u=at_) ∨ (x,at_)∈tail := by
  induction t generalizing start tail with
  | leaf v =>
    constructor
    · intro mem
      rcases List.mem_cons.mp mem with eq|later
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .inl ⟨.vertex _,rfl,rfl⟩
      · exact .inr later
    · rintro (⟨u,hx,atU⟩|later)
      · cases u
        exact List.mem_cons.mpr (.inl (Prod.ext hx.symm atU.symm))
      · exact List.mem_cons_of_mem _ later
  | join l e r il ir =>
    simp only [walk]
    rw [ir,il,next]
    constructor
    · rintro (⟨u,hx,atU⟩|⟨u,hx,atU⟩|later)
      · exact .inl ⟨.right u,hx,by simp only [offset]; omega⟩
      · exact .inl ⟨.left u,hx,by simp only [offset]; omega⟩
      · exact .inr later
    · rintro (⟨u,hx,atU⟩|later)
      · cases u with
        | left u => exact .inr (.inl ⟨u,hx,by simp only [offset] at atU; omega⟩)
        | right u => exact .inl ⟨u,hx,by simp only [offset] at atU; omega⟩
      · exact .inr (.inr later)

theorem name_mem (t : Tree n I Nat) (u : Site (shape t)) : name t u∈t.leaves := by
  induction t with
  | leaf x => cases u; simp [name,Tree.leaves]
  | join l e r il ir =>
    cases u with
    | left u => exact List.mem_append_left _ (il u)
    | right u => exact List.mem_append_right _ (ir u)

theorem name_surj (t : Tree n I Nat) {x : Fin n} (mem : x∈t.leaves) : ∃ u,name t u=x := by
  induction t with
  | leaf v => exact ⟨.vertex _,(List.mem_singleton.mp mem).symm⟩
  | join l e r il ir =>
    rcases List.mem_append.mp mem with left|right
    · obtain ⟨u,eq⟩ := il left; exact ⟨.left u,eq⟩
    · obtain ⟨u,eq⟩ := ir right; exact ⟨.right u,eq⟩

theorem name_unique (t : Tree n I Nat) (unique : t.leaves.Nodup) : Function.Injective (name t) := by
  induction t with
  | leaf => intro x y _; cases x; cases y; rfl
  | join l e r il ir =>
    obtain ⟨ul,ur,separate⟩ := List.nodup_append.mp unique
    intro x y eq
    cases x with
    | left x =>
      cases y with
      | left y => exact congrArg Site.left (il ul eq)
      | right y => exact (separate _ (name_mem l x) _ (name_mem r y) eq).elim
    | right x =>
      cases y with
      | left y => exact (separate _ (name_mem l y) _ (name_mem r x) eq.symm).elim
      | right y => exact congrArg Site.right (ir ur eq)

def write (table : Vector (Option A) n) (row : Fin n × A) := table.set row.1.val (some row.2) row.1.isLt
def scatter (rows : List (Fin n × A)) : Vector (Option A) n := rows.foldl write (Vector.replicate n none)

theorem write_read (table : Vector (Option A) n) (row : Fin n × A) (x : Fin n) :
    (write table row).get x=if row.1=x then some row.2 else table.get x := by
  change (table.set row.1.val (some row.2) row.1.isLt)[x.val]=_
  simp only [Vector.getElem_set,Fin.val_inj]
  rfl

theorem scatter_read (rows : List (Fin n × A)) (x : Fin n) (a : A) (present : (x,a)∈rows)
    (unique : ∀ b,(x,b)∈rows → b=a) : (scatter rows).get x=some a := by
  have loop (rows : List (Fin n × A)) (table : Vector (Option A) n)
      (present : (x,a)∈rows ∨ table.get x=some a) (unique : ∀ b,(x,b)∈rows → b=a) :
      (rows.foldl write table).get x=some a := by
    induction rows generalizing table with
    | nil => simpa using present
    | cons row rest ih =>
      apply ih (write table row) _ (fun b mem => unique b (List.mem_cons_of_mem _ mem))
      by_cases hit : row.1=x
      · refine .inr ?_
        rw [write_read,ite_eq_left hit]
        have price : row.2=a := unique row.2 (List.mem_cons.mpr (.inl (Prod.ext hit.symm rfl)))
        rw [price]
      · rw [write_read,ite_eq_right hit]
        rcases present with found|known
        · rcases List.mem_cons.mp found with eq|later
          · exact (hit (congrArg Prod.fst eq).symm).elim
          · exact .inl later
        · exact .inr known
  exact loop rows _ (.inl present) unique

theorem located (t : Tree n I Nat) (unique : t.leaves.Nodup) (u : Site (shape t)) :
    (scatter (walk t 0 []).entries).get (name t u)=some (offset u) := by
  apply scatter_read
  · exact (entries t 0 [] _ _).mpr (.inl ⟨u,rfl,by omega⟩)
  · intro k found
    obtain ⟨v,same,atV⟩ := ((entries t 0 [] _ _).mp found).resolve_right (by simp)
    obtain rfl := name_unique t unique same
    simpa only [Nat.zero_add] using atV.symm

end UndirectedSSSP.NativeMergePointers
