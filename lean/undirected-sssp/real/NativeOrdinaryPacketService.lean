import NativeOrdinaryExteriorHistory
import NativeOrdinaryServiceSound
import NativeBranchLightGraph

/-! Instantiate the ordinary callback on an actual positive packet child.
Its light edges retain their original edge indices. Exterior arrivals go
to the native inward handle, with a zero-length physical connection to
the chosen zero-fibre representative. Every resumption reuses the clock,
writer bank and prices of the preceding invocation. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketService
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeClockGaps (Route)
open NativeOrdinaryService (Receipt)
open NativeBranchDispatch (atom representative)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P) (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "geom" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows geom).get
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "idx" => NativeBranchAtomPrograms.index P child
local notation "G" => OriginalSSSP.Graph P.edges
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn src 0
local notation "point" => home ∘ (pts).site
local notation "ids" => NativeBranchLightGraph.ids P child
local notation "flags" => NativeBranchDispatch.flags P

def width : ℝ≥0 := ⟨(plan).width,(plan).positive.le⟩

theorem child_width : width P r saved=NativeBranchReserves.unit P child := by
  have inside : rep∈r.2.sites := List.mem_iff_get.mpr ⟨i.cast (by simp [NativeBranchWidthRuns.Run.sites]),rfl⟩
  have parent := (NativeBranchPieceCalendars.members P saved r.2.first).mp List.mem_cons_self
  have localSite := (NativeBranchPieceCalendars.members P saved rep).mp inside
  have same := NativeOrdinaryExteriorHistory.sameLow P parent.2.2 localSite.2.2 (parent.2.1.trans localSite.2.1.symm)
  apply NNReal.coe_injective
  change ((win r.2.first).low:ℝ)/32=(((win (representative P child)).low/32:ℝ≥0):ℝ)
  rw [localSite.1,same]
  push_cast
  rfl

theorem spans : NativeOrdinarySpanningHeader.Spans local_ (width P r saved) := by
  rw [child_width P r saved i]
  intro x y
  let g := OriginalLocal.tagged local_
  have lift {u v} (path : TruncatedPrim.Walk g (HandledPrimMST.four g conn).kept u v) :
      Bottleneck.Path (fun a b => ∃j,LocalArms.Uses local_ a j b ∧ ((local_).get j).weight<2*NativeBranchReserves.unit P child) u v := by
    induction path with
    | nil => exact .nil _
    | @cons a b v edge _ ih =>
      obtain ⟨⟨j,back⟩,_,left,right⟩ := edge
      refine .cons ⟨j,⟨_,rfl,rfl,?_⟩,NativeBranchLightGraph.light P child j⟩ ih
      cases back
      · exact .inl ⟨left,right⟩
      · exact .inr ⟨right,left⟩
  exact lift (HandledPrimMST.spanning g conn x y)

def original (j : Fin (ids).length) := NativeInducedParts.row P.edges flags child ((ids).get j)

theorem incident {x y w} (j : Fin (ids).length) (e : OriginalOutput.Incident (OriginalSSSP.Graph local_) j x w y) :
    OriginalOutput.Incident G (original P r i j) (home x) w (home y) := by
  obtain ⟨row,look,weight,ends⟩ := e
  obtain rfl := Option.some.inj look
  have read := (NativeBranchLightGraph.get P child j).trans (NativeInducedParts.get P.edges flags child ((ids).get j))
  have weight' : w=(P.edges.get (original P r i j)).weight := weight.symm.trans (congrArg OriginalOutput.Edge.weight read)
  rw [weight']
  apply NativeInducedParts.up P.edges flags child
  refine ⟨_,rfl,rfl,?_⟩
  simpa only [NativeBranchLightGraph.get] using ends

def project {a b w} (path : Route (OriginalSSSP.Graph local_) a b w) : Route G (home a) (home b) w := by
  induction path with
  | «point» => exact .point _
  | edge j w held => exact .edge (original P r i j) w (incident P r i j held)
  | join _ _ left right => exact .join left right
  | back _ ih => exact ih.back

def receipt {x w} (owned : atom P x=child) (walk : OriginalOutput.OriginalWalk G P.source x w) (floor : ℝ) :
    Receipt G P.source point := by
  let a := LocalCopies.native (idx x) .inward
  let routed := project P r i (NativeSubatomBusinessRows.approach local_ conn src 0 a)
  have last : home (idx x)=x := NativeInducedParts.site_index P.edges flags owned
  have leg := routed.back.walk
  change OriginalOutput.OriginalWalk G (home (idx x)) (point (handle a)) 0 at leg
  rw [last] at leg
  exact ⟨⟨handle a,w,floor⟩,by simpa only [add_zero] using walk.append leg⟩

def execute (opening : ℝ) (events : List (Nat × List (Receipt G P.source point))) :=
  let frames := events.map fun pair => (NativeOrdinaryExteriorHistory.frame P r saved pair.1,pair.2)
  NativeOrdinaryService.run local_ conn src 0 4 (by decide) (width P r saved) (plan).positive (spans P r saved i)
    opening (plan).cap frames

theorem attained (opening : ℝ) (events : List (Nat × List (Receipt G P.source point))) :
    PhysicalBusiness.Feasible G P.source point (execute P r saved i opening events).state.store.machine.body.physical.direct :=
  NativeOrdinaryServiceSound.executed local_ conn src 0 4 (by decide) (width P r saved) (plan).positive
    (spans P r saved i) (fun j => project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j)) _ _ _

theorem charged (opening : ℝ) (events : List (Nat × List (Receipt G P.source point))) :
    let counts := (execute P r saved i opening events).counts
    counts.rows≤2*(8*(ids).length+4*NativeBranchAtomPrograms.vertices P child) ∧
      counts.tests≤8*(ids).length+4*NativeBranchAtomPrograms.vertices P child :=
  NativeOrdinaryService.writer_work local_ conn src 0 4 (by decide) (width P r saved) (plan).positive (spans P r saved i) _ _ _

end UndirectedSSSP.NativeOrdinaryPacketService
