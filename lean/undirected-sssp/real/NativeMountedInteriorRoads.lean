import NativeOrdinaryGraftedMetric

/-! The complete clipped tape connects any two exposed original copies,
including copies separated by empty local bins. The arithmetic cost is the
difference of two stored prefix entries scaled back to original units. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedInteriorRoads
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Entry)
open NativeShadowSeeds (seed back)
open NativeClippedBoundaryTape (Row)
open NativeCertificateRouter (Fits Quote)
open NativeOrdinaryGraftedMetric (points)
open NativeWideDefining (Vertex)
open NativeOrdinaryGraftedService (inner)
set_option quotPrecheck false
set_option maxHeartbeats 850000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit p idx ε)
local notation "cache" => e.out.base.cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => inlet e.out.piece.atom.anchor
local notation "j" => (NativeAtomOrdinaryWord.scale q).rank
local notation "H" => NativeSubatomZeroNames.Cell E conn src j
local notation "pts" => NativeSubatomPositiveRoutes.anchors E conn src j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph E) (pts).site (NativeSubatomBusinessRows.wires E conn src j)
local notation "part" => e.out.piece.block
local notation "hosts" => NativeAtomReserves.hosts e
local notation "G" => NativeSelectedPaths.graph q.numerical

def handle (v : Vertex q × Fin 4) : H :=
  NativeSubatomBusinessRows.handle E conn src j (inner (inlet ((part).index v.1)) v.2)

def canonical (v : Vertex q) := (part).names.get ((part).index v)

theorem canonical_read (v : Vertex q) (saved : v∈e.tree.leaves) : canonical e v=v :=
  (part).lookup v (e.out.piece.names ▸ saved)

theorem anchor (eps : 0<ε) (v : Vertex q × Fin 4) :
    Fits (source:=hosts) (points:=points q) (canonical e v.1) (NativeAtomOrdinaryOffers.endpoint e j (handle e v)) := by
  let i := (part).index v.1
  let actor := inner (inlet i) v.2
  have app := NativeSubatomBusinessRows.approach E conn src j actor
  obtain ⟨leg,paid⟩ := NativeAtomOrdinaryOffers.route e eps app
  have nil : leg.cost=0 := by simpa only [NNReal.coe_zero,mul_zero] using paid
  have physical := NativeLegCoordinates.site (NativeGraftAtomCoordinates.positive (q:=q)) leg nil
  have timed := NativeLegCoordinates.phase leg nil
  have native : NativeAtomOrdinaryOffers.port cache actor.site=i := NativeAtomOrdinaryOffers.native cache i
  rw [native] at physical timed
  exact ⟨physical,timed⟩

variable (eps : 0<ε)
def offer (t : NativeOrdinaryBoundaryMetric.Tape net pts) (v w : Vertex q × Fin 4) : Row G (points q) :=
  let receipt := NativeAtomOrdinaryOffers.translate e j eps (t.road (handle e v) (handle e w))
  let leg := NativeCertificateRouter.transfer receipt.leg (anchor e eps v) (anchor e eps w)
  ⟨canonical e v.1,canonical e w.1,e.out.value,⟨receipt.amount,⟨leg,receipt.priced⟩⟩⟩

def tape (cp : 0<e.out.value) :=
  NativeOrdinaryBoundaryMetric.build E e.out.value conn src j 4 (by decide) cp (NativeAtomOrdinaryOffers.spans e cp)

theorem price (t : NativeOrdinaryBoundaryMetric.Tape net pts) (v w : Vertex q × Fin 4) :
    (offer e eps t v w).road.amount=(455/ε)*t.amount (handle e v) (handle e w) := rfl

theorem names (t : NativeOrdinaryBoundaryMetric.Tape net pts) (v w : Vertex q × Fin 4)
    (left : v.1∈e.tree.leaves) (right : w.1∈e.tree.leaves) :
    ((offer e eps t v w).src,(offer e eps t v w).dst)=(v.1,w.1) :=
  Prod.ext (canonical_read e _ left) (canonical_read e _ right)

end UndirectedSSSP.NativeMountedInteriorRoads
