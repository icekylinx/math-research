import NativeSparseComplete
import NativeShadowLeafOrder

/-! End-to-end ordering of the original directed wide planning rows.
Each row cheaper than its physical divergent height appears in the
shared sparse graph and its embedded leaves occur in that order in
the actual rebuilt clock forest. Root jobs follow their own DAG. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeWideSchedule
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled)
open NativeShadowChildren (Bank rebuild)
open NativeShadowLeafOrder (leaves)
open NativeShadowRouting (planning)
open NativeShadowGroups (embed)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "cp" => NativeCatalogBoundaries.catalog rows
local notation "rootList" => NativeShadowRootOrder.roots q limit
local notation "T" => NativeRecordLegs.Outer q
variable (idx : Compiled (NativeShadowMerge.records q limit)) (bank : Bank q limit idx)

theorem root_roster : (rootList).Perm (idx.kids (NativeRosterChildren.root rows)).toList := by
  change (rootList).Perm (idx.data.get (NativeRosterChildren.root rows)).toList
  rw [idx.proper,NativeRosterDirectory.arrays_at,List.toList_toArray]
  change ((NativeChildBuckets.bins cp (NativeChildBuckets.ordered cp (NativeShadowRootOrder.ranks q limit))).get (Fin.last (cp).slots)).Perm
    ((NativeChildBuckets.bins cp (cp).entries.attach).get (Fin.last (cp).slots))
  simp only [NativeChildBuckets.bins,BusinessIndex.bucketed_at]
  exact (NativeChildBuckets.ordered_perm cp (NativeShadowRootOrder.ranks q limit)).filter _

theorem partition : (leaves q limit idx bank).Perm (List.finRange _) := by
  let visited := fun a : Member rows => (rebuild q limit idx a bank).leaves
  have parts : ((rootList).flatMap visited).Perm ((rootList).flatMap (fun a => a.val.tree.leaves)) :=
    by
      apply List.Perm.flatMap_left
      intro a _
      exact NativeShadowChildren.names q limit idx a bank
  have all := ((root_roster q limit idx).map (fun a => a.val.tree)).trans
    (NativeRosterChildren.Compiled.roots idx)
  have joined := List.Perm.flatMap_right Tree.leaves all
  rw [List.flatMap_map] at joined
  have end_ := NativeForestVolume.all_names _ (NativeIntegerRouting.good rows)
  simpa only [leaves,NativeShadowLeafOrder.forest,List.flatMap_map,Function.comp_def,visited] using parts.trans (joined.trans end_)

theorem retained (a : NativeSparseGroupGraph.Arc rows (NativeShadowSeeds.input q limit).rows.length)
    (present : a∈NativeShadowGroups.arcs q limit) :
    [embed q ((planning q limit).get a.id).tail,embed q ((planning q limit).get a.id).head].Sublist
      (leaves q limit idx bank) := by
  let x := embed q ((planning q limit).get a.id).tail
  let y := embed q ((planning q limit).get a.id).head
  have saved := NativeSparseGroupGraph.retained rows (embed q) (NativeShadowGroups.height q limit) (planning q limit) a present
  have atX : x∈a.tail.val.tree.leaves := saved.2.2.2.1
  have atY : y∈a.head.val.tree.leaves := saved.2.2.2.2.1
  have arc : NativeSCCDFS.Edge (NativeCheapSiblingOrder.indexed (NativeShadowGroups.graph q limit) false)
      (address rows a.tail) (address rows a.head) := by
    apply (NativeCheapSiblingOrder.indexed_exact _ false _ _).mpr
    exact ⟨NativeSparseGroupGraph.cheap rows (planning q limit) a,List.mem_map.mpr ⟨a,present,rfl⟩,rfl,rfl⟩
  have shared := NativeSiblingParents.retained rows (embed q) (NativeShadowGroups.height q limit) (planning q limit) a present
  cases pa : a.tail.val.parent with
  | none =>
    have pz := shared.symm.trans pa
    obtain ⟨i,atI⟩ := List.mem_iff_get.mp ((NativeShadowRootOrder.root_iff q limit a.tail).mpr pa)
    obtain ⟨j,atJ⟩ := List.mem_iff_get.mp ((NativeShadowRootOrder.root_iff q limit a.head).mpr pz)
    have order := NativeShadowRootOrder.forward q limit i j (atI ▸ atJ ▸ arc)
    have move := NativeShadowLeafOrder.cross (fun u : Member rows => (rebuild q limit idx u bank).leaves) rootList i j order x y
      (atI ▸ (NativeShadowChildren.names q limit idx _ bank).mem_iff.mpr atX)
      (atJ ▸ (NativeShadowChildren.names q limit idx _ bank).mem_iff.mpr atY)
    simpa only [leaves,NativeShadowLeafOrder.forest,List.flatMap_map,Function.comp_def] using move
  | some p =>
    obtain ⟨parent,named,l,e,r,atParent,height⟩ := NativeGroupParents.exists_parent rows a.tail p pa
    have home : a.tail.val.parent=some (parent.val.node,e.height) := by rw [named,height];exact pa
    have source := (NativeRosterChildren.parent_group rows a.tail parent l r e atParent).mpr home
    have target := (NativeRosterChildren.parent_group rows a.head parent l r e atParent).mpr (shared.symm.trans home)
    obtain ⟨i,atI⟩ := NativeShadowLeafOrder.slot q limit idx parent a.tail source
    obtain ⟨j,atJ⟩ := NativeShadowLeafOrder.slot q limit idx parent a.head target
    have picked : NativeShadowFinish.actual q limit idx parent i j := by
      unfold NativeShadowFinish.actual
      rwa [atI,atJ]
    have move := NativeShadowLeafOrder.local_forward q limit idx bank parent l r e atParent i j picked x y
      (atI ▸ atX) (atJ ▸ atY)
    exact move.trans (NativeShadowLeafOrder.inside q limit idx bank parent)

def boundary (i : NativeShadowRouting.Occurrence q limit) :=
  NativeSparseComplete.boundary rows (embed q ((planning q limit).get i).tail) (embed q ((planning q limit).get i).head)

theorem forward (i : NativeShadowRouting.Occurrence q limit)
    (apart : ((planning q limit).get i).tail≠((planning q limit).get i).head)
    (cheap : ((planning q limit).get i).cost<NativeShadowGroups.height q limit (boundary q limit i)) :
    [embed q ((planning q limit).get i).tail,embed q ((planning q limit).get i).head].Sublist
      (leaves q limit idx bank) := by
  have separate : embed q ((planning q limit).get i).tail≠embed q ((planning q limit).get i).head := by
    intro equal
    apply apart
    apply Fin.ext
    have ids := congrArg Fin.val equal
    simp only [NativeShadowGroups.embed,Fin.val_natAdd] at ids
    omega
  obtain ⟨a,seen,id,_⟩ := NativeSparseComplete.retained rows (embed q) (NativeShadowGroups.height q limit) (planning q limit) i separate cheap
  simpa only [id] using retained q limit idx bank a seen

def run :=
  let idx := NativeRosterDirectory.build rows
  let bank := NativeShadowChildren.build q limit idx
  NativeShadowLeafOrder.forest q limit idx bank

theorem run_forward (i : NativeShadowRouting.Occurrence q limit)
    (apart : ((planning q limit).get i).tail≠((planning q limit).get i).head)
    (cheap : ((planning q limit).get i).cost<NativeShadowGroups.height q limit (boundary q limit i)) :
    [embed q ((planning q limit).get i).tail,embed q ((planning q limit).get i).head].Sublist
      ((run q limit).flatMap Tree.leaves) :=
  forward q limit (NativeRosterDirectory.build rows) (NativeShadowChildren.build q limit _) i apart cheap

end UndirectedSSSP.NativeWideSchedule
