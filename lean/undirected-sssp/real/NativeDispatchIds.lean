import NativeSourceDispatch
import NativeRootDispatch
import NativeStoredShadow

/-! The numerical DFS consults only the shared descriptor lists and the
global-to-local directory. The equations identify both its root stream
and its complete row vector with the physically witnessed discovery. -/

noncomputable section
set_option maxHeartbeats 1850000
namespace UndirectedSSSP.NativeDispatchIds
open NativeMergeHierarchy (Link Tree)
open NativeGroupProjection (address)
open NativeFinishCertificate (home Target)
open NativeFinishSelected (Directory localAddress tail)
open NativeSharedPlanning (Retained Cache)
open NativeClockGaps (Leg Anchors)
open NativeFinishProgram (Arc)
open NativeSourceDispatch (Table)
open OriginalOutput (Graph)
open scoped NNReal
variable {n v k b d : Nat} {I W X J : Type*} [LinearOrder W]
variable {graph : Graph X ℝ≥0 J} {pts : Anchors (Fin n) X}
variable (records : List (Link n I (Fin b))) (embed : Fin v→Fin n)
  (height : Fin (b+1)→W) (planning : Vector (ShadowCompiler.Row (Fin v) W) k)
variable (data : Cache records embed height planning)
variable {t : Tree n I Nat} (D : Directory records t d)

def targets (table : Table records embed height planning) (i : Fin d) :=
  (table.get (localAddress records D i)).filterMap (fun a => D.read a.val.head)

variable (Q : ℝ) (physical : (i : Fin k) → Leg graph pts (embed (planning.get i).tail) (embed (planning.get i).head))
  (fits : ∀a∈NativeSparseGroupGraph.run records embed height planning,∀i,a.tail=D.member i → (physical a.id).cost≤Q)

theorem projected (order : List (Fin n)) (table : Table records embed height planning)
    (stored : table=NativeSharedPlanning.route records embed height planning data order) (i : Fin d) :
    (NativeSourceDispatch.rows records embed height planning D Q physical fits table i).map Arc.target=
      targets records embed height planning D table i := by
  rw [NativeSourceDispatch.rows,List.map_filterMap,targets]
  apply List.filterMap_congr
  intro a seen
  rw [stored,NativeSharedPlanning.route_at] at seen
  have named := NativeGroupProjection.address_injective records (of_decide_eq_true (List.mem_filter.mp seen).2)
  have accepted : D.read a.val.tail=some i := (D.lookup _ _).mpr named
  have projection := NativeFinishSelected.selected_target records embed height planning D Q physical fits i
    (tail records embed planning a.val) a
  rw [ite_eq_left (And.intro accepted rfl)] at projection
  change ((NativeFinishSelected.accept records embed height planning D Q physical fits i _ a).map Target.arc).map Arc.target=_
  rw [Option.map_map]
  exact projection

variable (cert : NativeCertificateTour.Certificate graph pts t) (joined : t.Joined) (clean : t.leaves.Nodup)
  (z : Fin n) (hz : z∈t.leaves)

theorem ids (order : List (Fin n)) (table : Table records embed height planning)
    (stored : table=NativeSharedPlanning.route records embed height planning data order)
    (sites : ∀i,order.filter (fun x => decide (home D.children i x))=
        NativeFinishCertificate.sites D.children cert joined z hz i) :
    Vector.ofFn (targets records embed height planning D table)=NativeFinishProgram.ids
      (NativeFinishCertificate.program D.children cert joined clean z hz
        (NativeFinishSelected.buckets records embed height planning D Q physical fits)) := by
  apply Vector.ext
  intro a ha
  let i : Fin d := ⟨a,ha⟩
  change (Vector.ofFn _).get i=(NativeFinishProgram.ids _).get i
  rw [show (Vector.ofFn (targets records embed height planning D table)).get i=_ from Vector.getElem_ofFn i.isLt,
    NativeFinishProgram.ids_read,←projected records embed height planning data D Q physical fits order table stored i]
  have chosen := NativeSourceDispatch.rows_eq records embed height planning data D Q physical fits order cert joined z hz table stored sites i
  rw [NativeSharedPlanning.buckets_eq] at chosen
  exact congrArg (List.map Arc.target) chosen

open NativeRosterDirectory (Compiled)
open NativeGroupKeys (Member)
open ExecutableFrontend (InputEdges SourceMask)
variable {N m : Nat} {es : InputEdges N m ℝ≥0} {s : Fin N} {mask : SourceMask es s}
set_option quotPrecheck false
variable (q : mask.Quotient) (limit : Nat)
local notation "old" => NativeShadowMerge.records q limit
local notation "phys" => (NativePhysicalPreorder.run (NativeIntegerRouting.state old)).sites
variable (idx : Compiled (NativeShadowMerge.records q limit)) (a : Member (NativeShadowMerge.records q limit))
  (l r : NativeRecordLegs.Outer q) (e : Link _ (NativeShadowMerge.Id q) Nat) (read : a.val.tree=.join l e r)
local notation "dir" => NativeRosterFinish.directory old idx a l r e read
local notation "f" => NativeCatalogTours.localData q limit a
local notation "width" => NativeShadowFinish.price q limit e.height
local notation "parentId" => address old a

def startPoint (label : NativeRootDispatch.Label (fun p => (idx.data.get p).size)) :=
  (NativeCertificateOrder.start ((idx.kids label.1).get label.2).val.tree).val

theorem start_at (i : Fin (idx.data.get parentId).size) :
    startPoint q limit idx ⟨parentId,i⟩=NativeFinishCertificate.rootSite (dir).children i := by
  unfold startPoint NativeFinishCertificate.rootSite
  rw [(dir).child_tree]
  rfl

theorem seeds (first : _) (named : first=startPoint q limit idx)
    (roots : _) (built : roots=NativeRootDispatch.distribute (fun p => (idx.data.get p).size) first phys) :
    NativeRootDispatch.read (fun p => (idx.data.get p).size) roots parentId=
      (NativeFinishCertificate.roots (dir).children (f).cert (f).joined (f).entry (f).located (width).coe_nonneg).map Arc.target := by
  subst roots
  subst first
  rw [NativeRootDispatch.read_at,NativeFinishCertificate.root_ids]
  let select (x) := decide (x∈a.val.tree.leaves)
  let matching (x) := (NativeFinishCertificate.rootBuckets (dir).children).get x
  have card (x) : matching x=(List.finRange (idx.data.get parentId).size).filter
      (fun i => decide (startPoint q limit idx ⟨parentId,i⟩=x)) := by
    simp only [matching,NativeFinishCertificate.rootBuckets,BusinessIndex.bucketed_at]
    apply List.filter_congr
    intro i _
    rw [start_at q limit idx a l r e read i]
    simp
  have apart (x) (absent : select x=false) : matching x=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i selected
    have id := (NativeFinishCertificate.root_bucketed (dir).children x i).mp selected
    have p := ((dir).children i).subset (NativeFinishCertificate.root_inside (dir).children i)
    exact (of_decide_eq_false absent) (id ▸ p)
  have one := NativeSourceDispatch.keep matching select phys apart
  have order : (phys).filter select=(f).order := NativePhysicalPreorder.catalog q limit a
  rw [order] at one
  exact (List.flatMap_congr (fun x _ => (card x).symm)).trans one.symm

end UndirectedSSSP.NativeDispatchIds
