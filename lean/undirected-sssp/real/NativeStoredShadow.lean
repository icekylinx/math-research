import NativeWideSchedule
import NativeSharedPlanning
import NativeShadowRun

/-! All finite parent scans receive the same stored sparse occurrences.
The root scan reads their already retained rows as well. Reference
equalities are erased when using an explicitly supplied input table. -/

noncomputable section
set_option maxHeartbeats 2100000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeStoredShadow
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Compiled)
open NativeShadowGroups (embed)
open NativeShadowRouting (planning)
open NativeFinishCertificate (home)
open NativeShadowChildren (Packet Bank)
open NativeCatalogBoundaries (catalog)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "original" => NativeShadowMerge.records q limit
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativePlanningLegs.points q
local notation "T" => NativeRecordLegs.Outer q
abbrev Shared := NativeSharedPlanning.Cache original (embed q) (NativeShadowGroups.height q limit) (planning q limit)
variable (idx : Compiled (NativeShadowMerge.records q limit)) (data : Shared q limit)
  (a : Member (NativeShadowMerge.records q limit)) (l r : NativeRecordLegs.Outer q)
  (e : Link _ (NativeShadowMerge.Id q) Nat) (atTree : a.val.tree=.join l e r)
local notation "D" => NativeRosterFinish.directory original idx a l r e atTree
local notation "f" => NativeCatalogTours.localData q limit a
local notation "Q" => NativeShadowFinish.price q limit e.height
local notation "d" => (idx.data.get (address original a)).size

def compile (B : NativeFinishCertificate.Buckets G pts (D).children (Q:ℝ))
    (same : B=NativeShadowFinish.buckets q limit idx a l r e atTree) :
    NativeFinishResult.Result G pts d (home (D).children) (NativeShadowFinish.actual q limit idx a)
      (f).cert.mass (Q:ℝ) (NativeShadowFinish.reserve q limit idx a l r e atTree) := by
  apply NativeFinishResult.build (D).children (f).cert (f).joined (f).unique (f).entry (f).located B (Q).coe_nonneg
    (NativeRosterFinish.size_positive original idx a l r e atTree)
  · exact fun i => (((D).children i).certificate (f).cert).mass_nonnegative
  · exact NativeRosterFinish.budgets original idx a l r e atTree (f).cert _ (f).priced
  · rw [same]
    intro i j arc
    exact (NativeFinishSelected.global original (embed q) (NativeShadowGroups.height q limit) (planning q limit) D (Q:ℝ)
      (NativePlanningLegs.occurrence q limit) (NativeShadowFinish.cheap q limit idx a l r e atTree)
      (f).cert (f).joined (f).unique (f).entry (f).located i j).mpr arc
  · rw [same]
    exact NativeFinishSelected.acyclic original (embed q) (NativeShadowGroups.height q limit) (planning q limit) D (Q:ℝ)
      (NativePlanningLegs.occurrence q limit) (NativeShadowFinish.cheap q limit idx a l r e atTree)
      (f).cert (f).joined (f).unique (f).entry (f).located (NativeShadowGroups.acyclic q limit)

theorem compile_eq (B) (same) : compile q limit idx a l r e atTree B same=
    NativeShadowFinish.build q limit idx a l r e atTree := by subst B;rfl

def build :=
  let B := NativeSharedPlanning.buckets original (embed q) (NativeShadowGroups.height q limit) (planning q limit) data D (Q:ℝ)
    (NativePlanningLegs.occurrence q limit) (NativeShadowFinish.cheap q limit idx a l r e atTree)
  compile q limit idx a l r e atTree B (NativeSharedPlanning.buckets_eq ..)

theorem build_eq : build q limit idx data a l r e atTree=NativeShadowFinish.build q limit idx a l r e atTree :=
  compile_eq q limit idx a l r e atTree _ (NativeSharedPlanning.buckets_eq ..)

def packet : Packet (Member original) G pts :=
  match read : a.val.tree with
  | .leaf _ => ⟨[],none⟩
  | .join l e r =>
    let out := build q limit idx data a l r e read
    ⟨NativeFinishRoster.children out (idx.kids (address original a)),some ⟨_,out.clock⟩⟩

theorem packet_eq : packet q limit idx data a=NativeShadowChildren.packet q limit idx a := by
  unfold packet
  split
  next x h =>
    unfold NativeShadowChildren.packet
    split
    next => rfl
    next _ _ _ h' => cases h.symm.trans h'
  next l e r h =>
    rw [build_eq,NativeShadowChildren.at_join q limit idx a l r e h]


def writes := (catalog original).entries.attach.map (fun a => (address original a,packet q limit idx data a))

theorem writes_eq : writes q limit idx data=NativeShadowChildren.writes q limit idx := by
  unfold writes NativeShadowChildren.writes
  simp only [packet_eq]

def bank : Bank q limit idx :=
  ⟨NativeMergePointers.scatter (writes q limit idx data),by
    intro a
    rw [writes_eq]
    exact (NativeShadowChildren.build q limit idx).saved a⟩

theorem bank_eq : bank q limit idx data=NativeShadowChildren.build q limit idx := by
  unfold bank NativeShadowChildren.build
  simp only [writes_eq]

def rootsFrom (edges : _)
    (eq : edges=NativeShadowGroups.graph q limit) : List (Member original) :=
  let ranks := Vector.ofFn (NativeMergeHierarchy.siblingRank (NativeCheapSiblingOrder.indexed edges false)
    (NativeCheapSiblingOrder.indexed edges true) (NativeCheapSiblingOrder.transpose edges)
    (by rw [eq];exact NativeShadowGroups.acyclic q limit))
  (NativeChildBuckets.bins (catalog original) (NativeChildBuckets.ordered (catalog original) ranks)).get (Fin.last _)

theorem rootsFrom_eq (edges) (eq) : rootsFrom q limit edges eq=NativeShadowRootOrder.roots q limit := by
  subst edges
  rfl

def roots :=
  let edges := data.arcs.map (NativeSparseGroupGraph.cheap original (planning q limit))
  rootsFrom q limit edges (congrArg (List.map (NativeSparseGroupGraph.cheap original (planning q limit))) data.actual)

theorem roots_eq : roots q limit data=NativeShadowRootOrder.roots q limit :=
  rootsFrom_eq q limit _ (congrArg (List.map (NativeSparseGroupGraph.cheap original (planning q limit))) data.actual)

/-- Materialize the child index and use it for all roots. -/
def forest :=
  let saved := bank q limit idx data
  let children := NativeShadowChildren.index q limit idx saved
  (roots q limit data).map (NativeIndexedGroups.rebuild children)

theorem forest_eq : forest q limit idx data=NativeShadowLeafOrder.forest q limit idx (NativeShadowChildren.build q limit idx) := by
  unfold forest
  rw [roots_eq,bank_eq]
  rfl

/-- A computed source may supply cached merge records and original planning
rows; consumers use the erased transport to the wide input specification. -/
def run (records : List (Link _ (NativeShadowMerge.Id q) (Fin _))) (records_eq : records=original)
    (plan : _) (plan_eq : plan=planning q limit) :=
  let directory := NativeRosterDirectory.build records
  let data := NativeSharedPlanning.prepare records (embed q) (NativeShadowGroups.height q limit) plan
  forest q limit (records_eq ▸ directory) (cast (congrArg₂ (fun rs ps => NativeSharedPlanning.Cache rs (embed q) (NativeShadowGroups.height q limit) ps) records_eq plan_eq) data)

theorem run_eq (records) (records_eq) (plan) (plan_eq) :
    run q limit records records_eq plan plan_eq=NativeWideSchedule.run q limit := by
  subst records
  subst plan
  exact forest_eq ..

theorem run_forward (records) (records_eq) (plan) (plan_eq) (i : NativeShadowRouting.Occurrence q limit)
    (apart : ((planning q limit).get i).tail≠((planning q limit).get i).head)
    (cheap : ((planning q limit).get i).cost<NativeShadowGroups.height q limit (NativeWideSchedule.boundary q limit i)) :
    [embed q ((planning q limit).get i).tail,embed q ((planning q limit).get i).head].Sublist
      ((run q limit records records_eq plan plan_eq).flatMap Tree.leaves) := by
  rw [run_eq]
  exact NativeWideSchedule.run_forward q limit i apart cheap

def scheduled :=
  let records := NativeShadowRun.records q limit
  let plan := planning q limit
  run q limit records (NativeShadowRun.exact q limit) plan rfl

theorem scheduled_eq : scheduled q limit=NativeWideSchedule.run q limit :=
  run_eq q limit _ (NativeShadowRun.exact q limit) _ rfl

end UndirectedSSSP.NativeStoredShadow
