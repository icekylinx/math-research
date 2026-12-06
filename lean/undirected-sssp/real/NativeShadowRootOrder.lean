import NativeShadowGroups
import NativeSiblingParents
import NativeChildBuckets

/-! Top-level native roots are separate jobs, each with its own
certificate clock. Integer DAG ranks order these jobs, including
forward planning edges between distinct connected certificates. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeShadowRootOrder
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeCatalogBoundaries (catalog)
open NativeCheapSiblingOrder (indexed)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "cp" => catalog rows
local notation "edges" => NativeShadowGroups.graph q limit

def ranks :=
  let labels := NativeMergeHierarchy.siblingRank (indexed edges false) (indexed edges true)
    (NativeCheapSiblingOrder.transpose edges) (NativeShadowGroups.acyclic q limit)
  Vector.ofFn labels

theorem ahead (x y) (arc : NativeSCCDFS.Edge (indexed edges false) x y) :
    (ranks q limit).get x<(ranks q limit).get y := by
  have readAt (i) : (ranks q limit).get i=NativeMergeHierarchy.siblingRank (indexed edges false) (indexed edges true)
      (NativeCheapSiblingOrder.transpose edges) (NativeShadowGroups.acyclic q limit) i :=
    Vector.getElem_ofFn i.isLt
  rw [readAt,readAt]
  exact NativeMergeHierarchy.siblingRank_forward (NativeCheapSiblingOrder.transpose edges) (NativeShadowGroups.acyclic q limit) arc

def roots :=
  let table := NativeChildBuckets.bins cp (NativeChildBuckets.ordered cp (ranks q limit))
  table.get (Fin.last (cp).slots)

theorem parent_last (a : Member rows) : NativeForestCatalog.parent cp a=Fin.last (cp).slots ↔ a.val.parent=none := by
  unfold NativeForestCatalog.parent
  split
  next gone => simp [gone];rfl
  next p found =>
    have strict := (cp).parents a.val a.property p found
    have bounded := (cp).bounded a.val a.property
    simp only [found,reduceCtorEq,iff_false]
    intro eq
    have impossible := congrArg Fin.val eq
    change p.1=(cp).slots at impossible
    omega

theorem root_iff (a : Member rows) : a∈roots q limit ↔ a.val.parent=none := by
  unfold roots NativeChildBuckets.bins
  rw [BusinessIndex.bucketed_at,List.mem_filter]
  have all := (NativeChildBuckets.ordered_perm cp (ranks q limit)).mem_iff.mpr (List.mem_attach _ a)
  simp [all,parent_last]

theorem sorted : (roots q limit).Pairwise (fun a b =>
    (ranks q limit).get (address rows a)≤(ranks q limit).get (address rows b)) := by
  unfold roots NativeChildBuckets.bins
  rw [BusinessIndex.bucketed_at]
  exact (NativeIntegerBuckets.sorted (fun a : Member rows => (ranks q limit).get (address rows a)) (cp).entries.attach).filter _

theorem unique : (roots q limit).Nodup := by
  unfold roots NativeChildBuckets.bins
  rw [BusinessIndex.bucketed_at]
  apply List.Nodup.filter
  apply (NativeChildBuckets.ordered_perm cp (ranks q limit)).nodup_iff.mpr
  exact List.nodup_attach.mpr (List.Nodup.of_map NativeGroupRosters.Entry.node (cp).unique)

theorem forward (i j : Fin (roots q limit).length)
    (arc : NativeSCCDFS.Edge (indexed edges false)
      (address rows ((roots q limit).get i)) (address rows ((roots q limit).get j))) : i<j := by
  have strict := ahead q limit _ _ arc
  rcases lt_trichotomy i j with yes | equal | back
  · exact yes
  · subst j
    exact False.elim ((lt_irrefl _) strict)
  · exact False.elim ((not_le_of_gt strict) ((sorted q limit).rel_get_of_lt back))

end UndirectedSSSP.NativeShadowRootOrder
