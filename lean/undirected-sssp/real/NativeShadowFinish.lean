import NativeFinishResult
import NativeRosterFinish

/-! Every actual finite parent of the wide shadow forest obtains its
topological child ranks, true discovery representatives and adjacent
original-graph quotations from the same certificate-ordered DFS. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeShadowFinish
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled)
open NativeShadowGeometry (Price)
open NativeShadowGroups (embed)
open NativeShadowRouting (planning)
open NativeFinishCertificate (home)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativePlanningLegs.points q
local notation "rows" => NativeShadowMerge.records q limit
local notation "T" => NativeRecordLegs.Outer q
local notation "E" => Link P (NativeShadowMerge.Id q) Nat

def price (h : Nat) : ℝ≥0 := if h=0 then 0 else (NativeGateIndex.table q limit).value (h-1)

variable (idx : Compiled (NativeShadowMerge.records q limit)) (a : Member (NativeShadowMerge.records q limit))
  (l r : NativeRecordLegs.Outer q)
  (e : Link ((NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size)) (NativeShadowMerge.Id q) Nat)
  (atTree : a.val.tree=.join l e r)
local notation "D" => NativeRosterFinish.directory rows idx a l r e atTree
local notation "d" => (idx.data.get (address rows a)).size
local notation "Q" => price q limit e.height
local notation "f" => NativeCatalogTours.localData q limit a

include atTree in
theorem bound (i : Fin d) : e.height<(NativeGateIndex.table q limit).values.size+1 := by
  let u := (idx.kids (address rows a)).get i
  obtain ⟨j,load,_,parent⟩ := idx.covered u
  have label := Option.some.inj (load.symm.trans (idx.read (address rows a) i))
  have group : NativeForestCatalog.parent (NativeCatalogBoundaries.catalog rows) u=address rows a :=
    parent.symm.trans (congrArg Sigma.fst label)
  have saved := (NativeRosterChildren.parent_group rows u a l r e atTree).mp group
  exact NativeCatalogBoundaries.bounded rows u.val u.property (a.val.node,e.height) saved

theorem finite (i : Fin d) : NativeShadowGroups.height q limit (NativeCatalogBoundaries.cut rows ((D).member i))=(Q:Price) := by
  have level := NativeRosterFinish.child_level rows idx a l r e atTree i
  have cut : (NativeCatalogBoundaries.cut rows ((D).member i)).val=e.height := level
  have bounded := bound q limit idx a l r e atTree i
  by_cases zero : e.height=0 <;> simp [NativeShadowGroups.height,price,cut,zero,bounded]

theorem cheap (x : NativeSparseGroupGraph.Arc rows (NativeShadowSeeds.input q limit).rows.length)
    (seen : x∈NativeShadowGroups.arcs q limit) (i : Fin d) (source : x.tail=(D).member i) :
    (NativePlanningLegs.occurrence q limit x.id).cost≤(Q:ℝ) := by
  have saved := NativeSparseGroupGraph.retained rows (embed q) (NativeShadowGroups.height q limit) (planning q limit) x seen
  apply (NativePlanningLegs.retained q limit x seen Q _).le
  rw [←saved.2.1,source]
  exact finite q limit idx a l r e atTree i

def buckets := NativeFinishSelected.buckets rows (embed q) (NativeShadowGroups.height q limit) (planning q limit) D (Q:ℝ)
    (NativePlanningLegs.occurrence q limit) (cheap q limit idx a l r e atTree)

def actual (i j : Fin d) := NativeSCCDFS.Edge (NativeCheapSiblingOrder.indexed (NativeShadowGroups.graph q limit) false)
  (address rows ((idx.kids (address rows a)).get i)) (address rows ((idx.kids (address rows a)).get j))

def reserve (i : Fin d) := (((D).children i).certificate (f).cert).mass

def build : NativeFinishResult.Result G pts d (home (D).children) (actual q limit idx a)
    (f).cert.mass (Q:ℝ) (reserve q limit idx a l r e atTree) := by
  let B := buckets q limit idx a l r e atTree
  apply NativeFinishResult.build (D).children (f).cert (f).joined (f).unique (f).entry (f).located B (Q).coe_nonneg
    (NativeRosterFinish.size_positive rows idx a l r e atTree)
  · exact fun i => (((D).children i).certificate (f).cert).mass_nonnegative
  · exact NativeRosterFinish.budgets rows idx a l r e atTree (f).cert _ (f).priced
  · intro i j arc
    exact (NativeFinishSelected.global rows (embed q) (NativeShadowGroups.height q limit) (planning q limit) D (Q:ℝ)
      (NativePlanningLegs.occurrence q limit) (cheap q limit idx a l r e atTree)
      (f).cert (f).joined (f).unique (f).entry (f).located i j).mpr arc
  · exact NativeFinishSelected.acyclic rows (embed q) (NativeShadowGroups.height q limit) (planning q limit) D (Q:ℝ)
      (NativePlanningLegs.occurrence q limit) (cheap q limit idx a l r e atTree)
      (f).cert (f).joined (f).unique (f).entry (f).located (NativeShadowGroups.acyclic q limit)

/-- An opening anywhere in this selected child has a numbered physical
leg to its actual discovery representative covered by its stored reserve. -/
theorem access (i : Fin (d-1+1)) (x : Fin P)
    (inside : x∈((D).children (((build q limit idx a l r e atTree).order.get i).1)).tree.leaves) :
    let out := build q limit idx a l r e atTree
    ∃ leg : NativeClockGaps.Leg G pts x (out.clock.anchor.get i),
      leg.cost≤out.clock.reserve.get i := by
  let out := build q limit idx a l r e atTree
  let child := (D).children (out.order.get i).1
  let certificate := child.certificate (f).cert
  let joined := child.joined (f).joined
  have selected : out.clock.anchor.get i∈child.tree.leaves := out.belongs i
  refine ⟨certificate.route joined x (out.clock.anchor.get i) inside selected,?_⟩
  change _≤out.clock.reserve.get i
  rw [out.charged]
  exact certificate.route_cost joined x (out.clock.anchor.get i) inside selected

end UndirectedSSSP.NativeShadowFinish
