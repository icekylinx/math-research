import NativeAssignedRegularRequests
import NativeClockOffsets
import NativeAssignedFlatEuler
import NativeAssignedFlatReceipts

/-! The first adjustment reads the actual old endpoint directory and a
single shared Euler index per root. A row in a different root emits no
assignment; a same-root row uses exactly one numerical LCA query. The
semantic leaves and permission certificates occur only in proofs. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularRows
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Side)
open NativeSoftBodyEulerQueries (Index build query)
open NativeSoftBodyEulerWords (name)
open NativeAssignedRegularRequests (Row)
open NativeAssignedRegularScan (Request)
open NativeClockQueries (encode)
open OrderedCuts (Location permits)
open NativeOldRegistration (test localTest localTest_exact)
open MarkTree (Site)

variable {d count : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ) (direction : Fin d→Side)

structure Input where
  tail : Fin d
  head : Fin d
  work : ℝ
  root_bound : (whereAt tail).tree<count
  legal : test (max work (max (allowance tail) (allowance head))) (whereAt tail) (whereAt head)=true
  tail_safe : direction tail≠.front→allowance tail≤work
  head_safe : direction head≠.rear→allowance head≤work

structure Directory (count : Nat) where
  coordinates : Vector (Nat×Nat) d
  exact : ∀i,coordinates.get i=encode (whereAt i)
  roots : Vector Index count
  roots_exact : ∀i : Fin count,roots.get i=build (trees i.val)
  payloads : Vector (Array NativeSoftBodyEulerWords.Word) count
  payloads_exact : ∀i : Fin count,payloads.get i=NativeAssignedFlatEuler.cache (trees i.val)

def bank (trees : Nat→ClockTree) (count : Nat) : Vector Index count :=
  Vector.ofFn (fun i : Fin count => build (trees i.val))

theorem bank_read (i : Fin count) : (bank trees count).get i=build (trees i.val) :=
  Vector.getElem_ofFn _

def prepare (coordinates : Vector (Nat×Nat) d) (exact : ∀i,coordinates.get i=encode (whereAt i)) : Directory whereAt count :=
  ⟨coordinates,exact,bank trees count,bank_read,
    Vector.ofFn (fun i : Fin count => NativeAssignedFlatEuler.cache (trees i.val)),fun _ => Vector.getElem_ofFn _⟩

variable (entries : Directory whereAt count) (r : Input (count:=count) whereAt allowance direction)

private theorem same_roots (same : (entries.coordinates.get r.tail).1=(entries.coordinates.get r.head).1) :
    (whereAt r.tail).tree=(whereAt r.head).tree := by
  simpa only [entries.exact,encode] using same

private theorem heads (x y : Location trees) (same : x.tree=y.tree) :
    y=⟨x.tree,same.symm ▸ y.site⟩ := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  dsimp only at same ⊢
  subst j
  rfl

/-- All data fields used by `issue` are fetched from numeric arrays. -/
def localRow (same : (entries.coordinates.get r.tail).1=(entries.coordinates.get r.head).1) :
    Row whereAt allowance direction := by
  let i := (whereAt r.tail).tree
  let x := (whereAt r.tail).site
  let equal := same_roots whereAt allowance direction entries r same
  let y : Site (trees i) := (show Site (trees (whereAt r.tail).tree) from equal.symm ▸ (whereAt r.head).site)
  let left := entries.coordinates.get r.tail
  let right := entries.coordinates.get r.head
  have head : whereAt r.head=⟨i,y⟩ := heads (whereAt r.tail) (whereAt r.head) equal
  have left_eq : left.2=NativeClockLCA.offset x := by simp only [left,entries.exact,encode,x]
  have right_eq : right.2=NativeClockLCA.offset y := by rw [show right=encode (whereAt r.head) from entries.exact _,head];rfl
  have root_eq : left.1=i := by simp only [left,entries.exact,encode,i]
  have bound : left.1<count := root_eq ▸ r.root_bound
  let raw := query (entries.roots.get ⟨left.1,bound⟩) left.2 right.2
  let payload := entries.payloads.get ⟨left.1,bound⟩
  let physical := payload[raw.ownerSlot]?.getD raw
  have observed : raw=NativeSoftBodyEulerWords.name 0 0 (NativeVirtualRosters.lca x y) := by
    dsimp only [raw]
    rw [entries.roots_exact]
    simp only [Fin.val_mk]
    rw [root_eq,left_eq,right_eq]
    exact NativeSoftBodyEulerQueries.query_exact x y
  have selected : physical=NativeAssignedFlatEulerTags.select (NativeVirtualRosters.lca x y) 0 0 none := by
    change NativeAssignedFlatEuler.query (entries.roots.get ⟨left.1,bound⟩)
      (entries.payloads.get ⟨left.1,bound⟩) left.2 right.2=_
    rw [entries.roots_exact,entries.payloads_exact]
    simp only [Fin.val_mk]
    rw [root_eq,left_eq,right_eq]
    exact NativeAssignedFlatEuler.query_word x y
  exact {
    tail := r.tail
    head := r.head
    root := i
    first := x
    last := y
    tail_at := rfl
    head_at := head
    leftWord := left.2
    rightWord := right.2
    left_eq := left_eq
    right_eq := right_eq
    joint := raw
    joint_eq := observed
    physical := physical
    resolved := selected.symm ▸ NativeAssignedFlatReceipts.located (NativeVirtualRosters.lca x y)
    normalized := fun shape => selected.trans (NativeAssignedFlatEulerTags.actual shape _)
    work := r.work
    allowed := by
      have allowed := r.legal
      have tail : whereAt r.tail=⟨i,x⟩ := rfl
      rw [tail,head] at allowed
      exact (localTest_exact _ _ _).mp (by simpa only [test,dite_true] using allowed)
    tail_safe := r.tail_safe
    head_safe := r.head_safe }

def issue : Option (Request whereAt allowance) :=
  if same : (entries.coordinates.get r.tail).1=(entries.coordinates.get r.head).1 then
    NativeAssignedRegularRequests.issue whereAt allowance direction (localRow whereAt allowance direction entries r same)
  else none

theorem different (other : (entries.coordinates.get r.tail).1≠(entries.coordinates.get r.head).1) :
    test r.work (whereAt r.tail) (whereAt r.head)=true := by
  have different : (whereAt r.tail).tree≠(whereAt r.head).tree := by simpa only [entries.exact,encode] using other
  simpa only [test,dite_eq_right different] using r.legal

theorem unnecessary (none : issue whereAt allowance direction entries r=none) :
    test r.work (whereAt r.tail) (whereAt r.head)=true := by
  unfold issue at none
  split at none
  · rename_i same
    have valid := NativeAssignedRegularRequests.unnecessary whereAt allowance direction
      (localRow whereAt allowance direction entries r same) none
    have head := (localRow whereAt allowance direction entries r same).head_at
    have tail := (localRow whereAt allowance direction entries r same).tail_at
    change test (localRow whereAt allowance direction entries r same).work
      (whereAt (localRow whereAt allowance direction entries r same).tail)
      (whereAt (localRow whereAt allowance direction entries r same).head)=true
    rw [tail,head]
    simpa only [test,dite_true] using (localTest_exact _ _ _).mpr valid
  · exact different whereAt allowance direction entries r ‹_›

def generated (rows : List (Input (count:=count) whereAt allowance direction)) :=
  rows.filterMap (issue whereAt allowance direction entries)

theorem volume (rows : List (Input (count:=count) whereAt allowance direction)) :
    (generated whereAt allowance direction entries rows).length≤rows.length := List.length_filterMap_le ..

/-- Each input performs two coordinate reads and one root comparison;
only equal-root pairs perform an LCA query, read its cached plateau
owner and apply the three guarded tests.
The selected requests share one endpoint scatter table. -/
def work (rows : List (Input (count:=count) whereAt allowance direction)) : Nat :=
  let selected := generated whereAt allowance direction entries rows
  let scanned := NativeAssignedRegularScan.run whereAt allowance selected
  8*rows.length+scanned.reads+scanned.comparisons+scanned.writes

theorem work_bound (rows : List (Input (count:=count) whereAt allowance direction)) :
    work whereAt allowance direction entries rows≤d+11*rows.length := by
  have scanned := NativeAssignedRegularScan.work whereAt allowance (generated whereAt allowance direction entries rows)
  have selected := volume whereAt allowance direction entries rows
  dsimp only [work]
  omega

/-- One table per physical root is shared by all registered operations
and hooks. Its setup and the complete row loop are charged separately. -/
def payloadSetup (trees : Nat→ClockTree) (count : Nat) :=
  ((List.finRange count).map (fun i => NativeAssignedFlatEuler.setup (trees i.val))).sum

theorem setup_bound (trees : Nat→ClockTree) (count : Nat) :
    payloadSetup trees count≤14*((List.finRange count).map (fun i => OrderedCuts.rank.lpack (trees i.val))).sum := by
  have sum (xs : List (Fin count)) :
      (xs.map (fun i => NativeAssignedFlatEuler.setup (trees i.val))).sum≤
        14*(xs.map (fun i => OrderedCuts.rank.lpack (trees i.val))).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (NativeAssignedFlatEuler.setup_bound _) ih
  exact sum _

theorem with_setup (rows : List (Input (count:=count) whereAt allowance direction)) :
    payloadSetup trees count+work whereAt allowance direction entries rows≤
      14*((List.finRange count).map (fun i => OrderedCuts.rank.lpack (trees i.val))).sum+(d+11*rows.length) :=
  Nat.add_le_add (setup_bound trees count) (work_bound whereAt allowance direction entries rows)

theorem issuer (shape : ∀i : Fin count,BarrierOrder.HeightOrdered (trees i.val))
    (rows : List (Input (count:=count) whereAt allowance direction)) (i : Fin d) (w : NativeSoftBodyEulerWords.Word) (found : (NativeAssignedRegularScan.run whereAt allowance (generated whereAt allowance direction entries rows)).words.get i=some w) :
    ∃r∈rows,∃same : (entries.coordinates.get r.tail).1=(entries.coordinates.get r.head).1,
      let pair := NativeAssignedRegularRows.localRow whereAt allowance direction entries r same
      (i=pair.tail ∨ i=pair.head) ∧ w=NativeSoftBodyEulerWords.name 0 0 (NativePlateauHosts.promote (NativeVirtualRosters.lca pair.first pair.last)) := by
  obtain ⟨req,on,id,word⟩ := NativeAssignedFlatReceipts.fromRun whereAt allowance _ i w found
  obtain ⟨r,listed,issued⟩ := List.mem_filterMap.mp on
  unfold NativeAssignedRegularRows.issue at issued
  split at issued
  next same =>
    let pair := NativeAssignedRegularRows.localRow whereAt allowance direction entries r same
    obtain ⟨number,side⟩ := NativeAssignedRegularRequests.selected whereAt allowance direction pair req issued
    refine ⟨r,listed,same,?_,word.symm.trans (number.trans (pair.normalized (shape ⟨pair.root,r.root_bound⟩)))⟩
    rw [←id]
    exact side.elim (fun h => .inl h.1) (fun h => .inr h.1)
  next => contradiction

end UndirectedSSSP.NativeAssignedRegularRows
