import NativeBufferedForest

/-! Membership and forward arc order in the actual final parent bucket
of an arbitrary buffered forest. The proof uses the computed integer
rank of each root. -/
noncomputable section
namespace UndirectedSSSP.NativeBufferedRootOrder
open NativeForestCatalog (Catalog Member node)
open NativeCheapSiblingOrder (CheapRow indexed)
open NativeMergeHierarchy (Acyclic)
open NativeSCCDFS (Edge)
variable {n w : Nat} {I X : Type*} [LinearOrder X] (cat : Catalog n I) (rows : List (CheapRow w (cat.slots+1) X))
variable (dag : Acyclic (indexed rows false))
def rank := Vector.ofFn (NativeMergeHierarchy.siblingRank (indexed rows false) (indexed rows true) (NativeCheapSiblingOrder.transpose rows) dag)

theorem last (a : Member cat) : NativeForestCatalog.parent cat a=Fin.last cat.slots ↔ a.val.parent=none := by
  unfold NativeForestCatalog.parent
  split
  next gone => simp [gone];rfl
  next p found =>
    have strict := cat.parents a.val a.property p found
    have bounded := cat.bounded a.val a.property
    simp only [found,reduceCtorEq,iff_false]
    intro h
    have val := congrArg Fin.val h
    change p.1=cat.slots at val
    omega

theorem member (a : Member cat) : a∈NativeBufferedForest.orderedRoots cat rows dag ↔ a.val.parent=none := by
  unfold NativeBufferedForest.orderedRoots NativeChildBuckets.bins
  rw [BusinessIndex.bucketed_at,List.mem_filter]
  have all := (NativeChildBuckets.ordered_perm cat (rank cat rows dag)).mem_iff.mpr (List.mem_attach _ a)
  change _∈NativeChildBuckets.ordered cat (rank cat rows dag) ∧ _ ↔ _
  simp [all,last]

theorem pairwise : (NativeBufferedForest.orderedRoots cat rows dag).Pairwise
    (fun a b => ¬Edge (indexed rows false) (node cat b).castSucc (node cat a).castSucc) := by
  unfold NativeBufferedForest.orderedRoots NativeChildBuckets.bins
  rw [BusinessIndex.bucketed_at]
  apply List.Pairwise.filter
  let table := rank cat rows dag
  have all := NativeIntegerBuckets.sorted (fun a : Member cat => table.get (node cat a).castSucc) cat.entries.attach
  apply all.imp
  intro a b early edge
  have read (i) : table.get i=NativeMergeHierarchy.siblingRank _ _ (NativeCheapSiblingOrder.transpose rows) dag i :=
    Vector.getElem_ofFn i.isLt
  rw [read,read] at early
  exact (NativeMergeHierarchy.siblingRank_forward (NativeCheapSiblingOrder.transpose rows) dag edge).not_ge early

end UndirectedSSSP.NativeBufferedRootOrder
