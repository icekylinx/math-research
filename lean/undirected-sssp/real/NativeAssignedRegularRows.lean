import NativeAssignedRegularRequests
import NativeClockOffsets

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

def bank (trees : Nat→ClockTree) (count : Nat) : Vector Index count :=
  Vector.ofFn (fun i : Fin count => build (trees i.val))

theorem bank_read (i : Fin count) : (bank trees count).get i=build (trees i.val) :=
  Vector.getElem_ofFn _

def prepare (coordinates : Vector (Nat×Nat) d) (exact : ∀i,coordinates.get i=encode (whereAt i)) : Directory whereAt count :=
  ⟨coordinates,exact,bank trees count,bank_read⟩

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
    joint := query (entries.roots.get ⟨left.1,bound⟩) left.2 right.2
    joint_eq := by
      rw [entries.roots_exact]
      simp only [Fin.val_mk]
      rw [root_eq,left_eq,right_eq]
      exact NativeSoftBodyEulerQueries.query_exact x y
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
only equal-root pairs perform an LCA query and the three guarded tests.
The selected requests share one endpoint scatter table. -/
def work (rows : List (Input (count:=count) whereAt allowance direction)) : Nat :=
  let selected := generated whereAt allowance direction entries rows
  let scanned := NativeAssignedRegularScan.run whereAt allowance selected
  7*rows.length+scanned.reads+scanned.comparisons+scanned.writes

theorem work_bound (rows : List (Input (count:=count) whereAt allowance direction)) :
    work whereAt allowance direction entries rows≤d+10*rows.length := by
  have scanned := NativeAssignedRegularScan.work whereAt allowance (generated whereAt allowance direction entries rows)
  have selected := volume whereAt allowance direction entries rows
  dsimp only [work]
  omega

end UndirectedSSSP.NativeAssignedRegularRows
