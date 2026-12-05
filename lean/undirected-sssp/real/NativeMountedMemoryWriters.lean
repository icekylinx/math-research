import NativeMountedMemoryDispatch

/-! Every generated short or reset occurrence in a recursive atom
enters the actual copied writer bank after both memory placements.
The final physical pointers pay the working fee and the two memory
allowances of their own original input endpoints. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryWriters
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeCopiedRows (Copy)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOldRegistration (Demand test)
open NativeAtomCopyDispatch (digit)
open NativeMountedMemoryCoverage (Routed)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 900000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "K" => NativeMemoryJobs.capacity q D
local notation "par" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q par
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T (par).guard
local notation "M" => NativeBodyMemory.fromGeometry G
variable (η : ℝ)
local notation "L" => NativeMemoryRegistration.raw q par D ε η 0
local notation "pt" => NativeMemoryJobs.clock q par D ε η (NativeMemoryRegistration.micro q)

def Record : (o : Demand E)→Routed fees f eps o→Prop
  | .original ord op,r =>
      ∀v∈NativeBodyMemory.operationVariants G M op,∀launch : Fin 2,∃a b : Fin 2,
      let old : NativeCopiedRows.Registered E K := ⟨ord,op,r.left,r.right,r.left⟩
      let z := NativeMemoryCopies.row old a b (NativeMemoryLaunch.lane op.dispatch a launch)
      z∈NativeCopiedRows.register ops (L).placement (L).permits ∧
      (NativeMemoryCopies.tracks op.tail.role=true → NativeMemoryCopies.read M z.tail=some v.band.tail) ∧
      (NativeMemoryCopies.tracks op.head.role=true → NativeMemoryCopies.read M z.head=some v.band.head) ∧
      (NativeMemoryCopies.tracks op.tail.role=false → a=0) ∧ (NativeMemoryCopies.tracks op.head.role=false → b=0) ∧
      test (max (NativeDelays.operation ε (par).guard T op).work
        (max (2*η*NativeBodyMemory.radius G z.tail.site) (2*η*NativeBodyMemory.radius G z.head.site))) (pt z.tail) (pt z.head)=true
  | .host w,r =>
      let x := NativeMemoryCopies.lift (⟨⟨w.host,.hard⟩,r.left⟩ : Copy N K) 0
      let y := NativeMemoryCopies.lift (⟨⟨w.guest,.late⟩,r.right⟩ : Copy N K) 0
      ⟨x,.direct x.index.val,[.hostWake (NativeCopiedRows.fire T (L).placement y) w.beta]⟩∈(NativeCopiedReceipts.compiled L).batches ∧
        test ((ε:ℝ)*w.beta) (pt x) (pt y)=true

theorem record (nonnegative : 0≤η) (demand : Demand E) (made : demand.Generated (par).guard T)
    (r : Routed fees f eps demand) : Record fees f eps η demand r := by
  cases demand with
  | original num op =>
    intro v legal launch
    obtain ⟨a,b,listed,tail,head,frozenTail,frozenHead⟩ := NativeMountedMemoryDispatch.variant fees f eps 0 η made r v legal launch
    exact ⟨a,b,listed,tail,head,frozenTail,frozenHead,NativeMemoryOperating.edge q par D ε η ε.coe_nonneg nonnegative
      (by norm_num [NativeRadialCompiler.parameters]) (fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape) 0 _ listed⟩
  | host w => exact NativeMountedMemoryDispatch.host fees f eps 0 η w made r

def Posted (op : Demand E) := ∃r,Record fees f eps η op r

theorem posted (nonnegative : 0≤η) (demand : Demand E) (made : demand.Generated (par).guard T)
    (routed : Nonempty (Routed fees f eps demand)) : Posted fees f eps η demand := by
  obtain ⟨r⟩ := routed
  exact ⟨r,record fees f eps η nonnegative demand made r⟩

theorem fired (nonnegative : 0≤η) (i : Fin f.roots.size) {u v : Vertex q × Fin 4} (op : Demand E)
    (made : op.Generated (par).guard T) (actual : Nonempty (NativeMountedCopySeats.Fired fees f eps f.roots[i] u v op (f.member i)))
    (left : role q u.1=op.tail) (right : role q v.1=op.head) : Posted fees f eps η op := by
  obtain ⟨opening⟩ := actual
  exact posted fees f eps η nonnegative op made (NativeMountedMemoryCoverage.route fees f eps i op left right opening)

variable (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell)) (e : Entry q limit p index ε)
  (on : (item f.roots[i].shell z).cell=some e) (pos : 0<e.out.value)
  (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
local notation "cache" => e.out.base.cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "graph" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "j" => (NativeAtomOrdinaryWord.scale q).rank
local notation "rows" => (cache).short
local notation "wires" => NativeSubatomProgram.rows graph conn (inlet e.out.piece.atom.anchor) j
include on pos mode

theorem short (nonnegative : 0≤η) (k : Fin (wires).length) (j' : Fin (rows).length)
    (number : ((wires).get k).id=some (NativeAtomOrdinaryWord.rowId cache j'))
    (left : ((wires).get k).tail.site=inlet ((rows).get j').fromPort)
    (right : ((wires).get k).head.site=inlet ((rows).get j').toPort) :
    Posted fees f eps η ((rows).get j').demand := by
  let op := (rows).get j'
  let head := NativeMountedCopySeats.short fees f eps f.roots[i] (f.member i) z e on pos mode k j' number left right
  exact fired fees f eps η nonnegative i op.demand op.generated head op.fromRole op.toRole

theorem reset (nonnegative : 0≤η) {op} (issued : op∈e.out.piece.atom.rows) (long : op∉rows)
    (a : LocalCopies.Copy (NativeAtomServiceGraph.block cache).size) (from_ : a.site=inlet op.fromPort)
    (valid : LocalCopies.legal (NativeSubatomProgram.grid graph conn (inlet e.out.piece.atom.anchor) j) a) :
    Posted fees f eps η op.demand :=
  fired fees f eps η nonnegative i op.demand op.generated
    (NativeMountedCopySeats.reset fees f eps f.roots[i] (f.member i) z e on pos mode issued long a from_ valid) op.fromRole op.toRole

end UndirectedSSSP.NativeMountedMemoryWriters
