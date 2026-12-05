import NativeMountedCopyCalendar
import NativeAtomResetProgram

/-! An actual original short arc or reset names both endpoints in the
issued physical packet. Its original fee pays the pair after final retiming. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedCopySeats
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Root Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (address)
open NativeAtomCopyDispatch (digit)
open MarkTree (Site)
open OrderedCuts (rank permits)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (r : Root bank)
local notation "T" => NativeMountedExteriorInstall.install f eps r
local notation "clock" => NativeMountedCopyFibers.tree fees T
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "P" => (NativeRadialCompiler.parameters q.addresses.size).guard

theorem seat (x : Site (NativeOrdinaryGraftedService.mounted r)) (v : Vertex q) (d : Fin 4)
    (saved : (v,d)∈(T).bins.get ⟨rank x,OrderedCuts.rank_lt x⟩) :
    ∃i : Fin (NativeMountedCopyFibers.cell fees T x).ports.size,
      (NativeMountedCopyFibers.cell fees T x).ports[i.val]=(v,d) := by
  have saved_ : (v,d)∈(NativeMountedCopyFibers.cell fees T x).ports.toList := by
    simpa only [NativeMountedCopyFibers.read,List.toList_toArray,NativeMountedCopyFibers.order_mem] using saved
  obtain ⟨i,h,eq⟩ := List.mem_iff_getElem.mp saved_
  exact ⟨⟨i,by simpa using h⟩,by simpa using eq⟩

structure Fired (u v : Vertex q × Fin 4) (op : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical))
    (actual : r.raw∈NativeBufferedForest.run q limit) where
  from_ : Site clock
  target : Site clock
  left : NativeMountedCopyFibers.named fees T from_=some u
  right : NativeMountedCopyFibers.named fees T target=some v
  paid : permits (op.fee ε P (NativeRoles.table G)) from_ target
  normalized : permits (op.fee ε P (NativeRoles.table G))
    (NativeMountedCopyCalendar.normalize fees f eps r actual from_) (NativeMountedCopyCalendar.normalize fees f eps r actual target)

theorem realize (actual : r.raw∈NativeBufferedForest.run q limit) (x y : Site (NativeOrdinaryGraftedService.mounted r))
    (u v : Vertex q × Fin 4) (left : u∈(T).bins.get ⟨rank x,OrderedCuts.rank_lt _⟩)
    (right : v∈(T).bins.get ⟨rank y,OrderedCuts.rank_lt _⟩)
    (op : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical))
    (made : op.Generated P (NativeRoles.table G)) (from_ : role q u.1=op.tail)
    (paid : permits (op.fee ε P (NativeRoles.table G)) x y) : Nonempty (Fired fees f eps r u v op actual) := by
  obtain ⟨i,first⟩ := seat fees f eps r x u.1 u.2 left
  obtain ⟨j,last⟩ := seat fees f eps r y v.1 v.2 right
  have accepted := NativeMountedCopyFibers.lift fees T x y i j op made ((congrArg (fun z => role q z.1) first).trans from_) paid
  exact ⟨⟨_,_,(NativeMountedCopyFibers.original fees T x i).2.trans (congrArg some first),
    (NativeMountedCopyFibers.original fees T y j).2.trans (congrArg some last),accepted,
    NativeMountedCopyCalendar.paid fees f eps r actual accepted⟩⟩

variable (actual : r.raw∈NativeBufferedForest.run q limit) (z : Site (plain r.shell))
  (e : Entry q limit p index ε) (hit : (item r.shell z).cell=some e) (cp : 0<e.out.value)
  (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
local notation "cache" => e.out.base.cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => inlet e.out.piece.atom.anchor
local notation "j" => (NativeAtomOrdinaryWord.scale q).rank
local notation "shorts" => (cache).short
local notation "wires" => NativeSubatomProgram.rows E conn src j
local notation "name" => e.out.piece.block.names.get
include hit cp mode

theorem short (i : Fin (wires).length) (k : Fin (shorts).length)
    (number : ((wires).get i).id=some (NativeAtomOrdinaryWord.rowId cache k))
    (L : ((wires).get i).tail.site=inlet ((shorts).get k).fromPort)
    (R : ((wires).get i).head.site=inlet ((shorts).get k).toPort) :
    let a := (wires).get i
    let op := (shorts).get k
    Nonempty (Fired fees f eps r (name op.fromPort,digit a.tail) (name op.toPort,digit a.head) op.demand actual) := by
  let op := (shorts).get k
  let a := (wires).get i
  have legal := NativeOrdinaryGraftedDispatch.ends E conn src j a (List.get_mem _ i)
  exact realize fees f eps r actual _ _ _ _ (NativeOrdinaryGraftedDispatch.occupied r z e hit cp mode actual T op.fromPort a.tail L legal.1)
    (NativeOrdinaryGraftedDispatch.occupied r z e hit cp mode actual T op.toPort a.head R legal.2)
    op.demand op.generated op.fromRole (NativeOrdinaryGraftedDispatch.mountedShort r z e hit cp mode i k number L R)

theorem reset {op} (saved : op∈e.out.piece.atom.rows) (long : op∉shorts)
    (a : LocalCopies.Copy (NativeAtomServiceGraph.block cache).size) (from_ : a.site=inlet op.fromPort)
    (allowed : LocalCopies.legal (NativeSubatomProgram.grid E conn src j) a) :
    Nonempty (Fired fees f eps r (name op.fromPort,digit a) (name op.toPort,0) op.demand actual) := by
  let b := LocalCopies.native (inlet op.toPort) .inward
  exact realize fees f eps r actual _ _ _ _
    (NativeOrdinaryGraftedDispatch.occupied r z e hit cp mode actual T op.fromPort a from_ allowed)
    (NativeOrdinaryGraftedDispatch.occupied r z e hit cp mode actual T op.toPort b rfl (LocalCopies.native_legal _ _ _))
    op.demand op.generated op.fromRole (NativeOrdinaryGraftedDispatch.mountedReset r z e hit cp mode saved long a from_)

end UndirectedSSSP.NativeMountedCopySeats
