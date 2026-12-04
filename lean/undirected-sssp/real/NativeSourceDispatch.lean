import NativeSharedPlanning
import NativePhysicalPreorder
import NativeRosterFinish

/-! Stable dispatch by physical preorder and source-child address. Each
stored occurrence belongs to a single outgoing list. The induced DFS
rows equal the true certificate-ordered sweep, including its precise
occurrence order and its physical entry, exit and price. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeSourceDispatch
open NativeMergeHierarchy (Link Tree)
open NativeGroupProjection (address)
open NativeFinishCertificate (home Target)
open NativeFinishSelected (Directory localAddress tail)
open NativeSharedPlanning (Retained Cache)
open NativeClockGaps (Leg Anchors)
open NativeFinishProgram (Arc)
open OriginalOutput (Graph)
open scoped NNReal
variable {n v k b d : Nat} {I W X J : Type*} [LinearOrder W]
variable {graph : Graph X ℝ≥0 J} {pts : Anchors (Fin n) X}
variable (records : List (Link n I (Fin b))) (embed : Fin v→Fin n)
  (height : Fin (b+1)→W) (planning : Vector (ShadowCompiler.Row (Fin v) W) k)
variable (data : Cache records embed height planning)
abbrev Table := Vector (List (Retained records embed height planning)) ((NativeCatalogBoundaries.catalog records).slots+1)
variable {t : Tree n I Nat} (D : Directory records t d) (Q : ℝ)
  (physical : (i : Fin k) → Leg graph pts (embed (planning.get i).tail) (embed (planning.get i).head))
  (fits : ∀a∈NativeSparseGroupGraph.run records embed height planning,∀i,a.tail=D.member i → (physical a.id).cost≤Q)

def item (i : Fin d) (a : Retained records embed height planning) :=
  (NativeFinishSelected.accept records embed height planning D Q physical fits i (tail records embed planning a.val) a).map Target.arc

def rows (table : Table records embed height planning) (i : Fin d) :=
  (table.get (localAddress records D i)).filterMap (item records embed height planning D Q physical fits i)

variable (order : List (Fin n))
local notation "B" => NativeSharedPlanning.buckets records embed height planning data D Q physical fits

theorem at_leaf (i : Fin d) (x : Fin n) :
    ((data.points.get x).filter (fun a => decide (address records a.val.tail=localAddress records D i))).filterMap
      (item records embed height planning D Q physical fits i)=(B i x).map Target.arc := by
  rw [List.filterMap_filter,NativeSharedPlanning.buckets,List.map_filterMap]
  apply List.filterMap_congr
  intro a seen
  have hv := (NativeSharedPlanning.occurrence records embed height planning data x a).mp seen
  subst x
  by_cases source : a.val.tail=D.member i
  · simp only [source,localAddress,decide_true,ite_true,item]
  · have other : address records a.val.tail≠localAddress records D i := fun eq =>
      source (NativeGroupProjection.address_injective records eq)
    have missing : D.read a.val.tail≠some i := fun h => source ((D.lookup _ _).mp h)
    simp [other,NativeFinishSelected.accept,missing]

theorem outside (i : Fin d) (x : Fin n) (absent : ¬home D.children i x) : B i x=[] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro a seen
  have eq := (NativeSharedPlanning.occurrence records embed height planning data x a).mp seen
  by_cases found : D.read a.val.tail=some i
  · have named :=  (D.lookup _ _).mp found
    have root := NativeSparseGroupGraph.retained records embed height planning a.val a.property
    have member : x∈a.val.tail.val.tree.leaves := eq ▸ root.2.2.2.1
    exact (absent (by unfold home;rw [D.child_tree,←named];exact member)).elim
  · simp [NativeFinishSelected.accept,found]

theorem keep {A C : Type*} (f : A→List C) (select : A→Bool) (xs : List A)
    (away : ∀a,select a=false → f a=[]) : (xs.filter select).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : select a <;> simp [h,ih,away a]

variable (cert : NativeCertificateTour.Certificate graph pts t) (joined : t.Joined)
    (z : Fin n) (hz : z∈t.leaves)

theorem rows_eq (table : Table records embed height planning)
    (stored : table=NativeSharedPlanning.route records embed height planning data order)
    (sites : ∀i,order.filter (fun x => decide (home D.children i x))=
        NativeFinishCertificate.sites D.children cert joined z hz i) (i : Fin d) :
    rows records embed height planning D Q physical fits table i=
      NativeFinishCertificate.rows D.children cert joined z hz B i := by
  rw [rows,stored,NativeSharedPlanning.route_at,List.filter_flatMap,List.filterMap_flatMap,
    NativeFinishCertificate.rows,←sites i]
  rw [keep _ _ order]
  · exact List.flatMap_congr (fun x _ => at_leaf records embed height planning data D Q physical fits i x)
  · intro x no
    simp only [outside records embed height planning data D Q physical fits i x
      (of_decide_eq_false no),List.map_nil]

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
variable {N m : Nat} {es : InputEdges N m ℝ≥0} {s : Fin N} {mask : SourceMask es s}
set_option quotPrecheck false
theorem sites (q : mask.Quotient) (limit : Nat) (idx : NativeRosterDirectory.Compiled (NativeShadowMerge.records q limit))
    (a : Member (NativeShadowMerge.records q limit)) (l r : NativeRecordLegs.Outer q) (e) (read : a.val.tree=.join l e r)
    (i : Fin (idx.data.get (address (NativeShadowMerge.records q limit) a)).size) :
    let dir := NativeRosterFinish.directory (NativeShadowMerge.records q limit) idx a l r e read
    let f := NativeCatalogTours.localData q limit a
    let all := (NativePhysicalPreorder.run (NativeIntegerRouting.state (NativeShadowMerge.records q limit))).sites
    all.filter (fun x => decide (home dir.children i x))=NativeFinishCertificate.sites dir.children f.cert f.joined f.entry f.located i := by
  let rs := NativeShadowMerge.records q limit
  let dir := NativeRosterFinish.directory rs idx a l r e read
  let f := NativeCatalogTours.localData q limit a
  let all := (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
  have outer : all.filter (fun x => decide (x∈a.val.tree.leaves))=f.order := NativePhysicalPreorder.catalog q limit a
  change all.filter _=f.order.filter _
  rw [←outer,List.filter_filter]
  apply List.filter_congr
  intro x _
  simp
  exact fun member => (dir.children i).subset member

end UndirectedSSSP.NativeSourceDispatch
