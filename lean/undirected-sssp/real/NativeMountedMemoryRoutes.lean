import NativeMountedMemoryLifts
import NativeMountedMemorySteps

/-! Concatenate copied local words and exterior operations at their physical
endpoints, retaining every original writer and semantic demand in order. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryRoutes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field address)
open NativeMountedCopyMemory (Piece pieces atRoot)
open NativeGraftMoves (Port)
open NativeMountedMemoryCoverage (Routed)
open NativeMountedMemoryDirectory (Paid copy)
open NativeMountedMemorySlotBounds (label)
open NativeOldRegistration (Demand)
open OrderedCuts (rank permits)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option Elab.async false

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "par" => NativeRadialCompiler.parameters N
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q par)
local notation "roads" => NativeMountedExteriorInstall.install f eps
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "G" => NativeWideRows.edges q 4
local notation "whole" => NativeWideBlocks.bank G (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)

local notation "marks" => NativeMarkedFiberJobs.marks (D).names
local notation "fibers" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "addr" => NativeMarkedFiberJobs.location (D).count (D).names (D).fallback
local notation "copied" => NativeMountedMemoryDirectory.copy fees f eps
local notation "seat" => fun u : Vertex q × Fin 4 => (copied u).slot.val
local notation "basis" => NativeOldRegistration.base
local notation "live_" => NativeMarkedFiberJobs.live (D).count (D).names
local notation "shape" => fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape
local notation "E" => HardeningPipeline.edges q.numerical


local notation "Port_" => Vertex q × Fin 4
local notation "Request_" => Demand (HardeningPipeline.edges q.numerical)
variable (η : ℝ)

inductive Route : Port_→Port_→List Request_→Prop where
  | nil (u) : Route u u []
  | turn {u v w ids} (old : Route u v ids) (baseEq : basis (role q v.1)=basis (role q w.1))
      (move : Paid fees f eps 0 v w) : Route u w ids
  | row {u v w ids} (old : Route u v ids) (op : Request_) (left : role q v.1=op.tail) (right : role q w.1=op.head)
      (pay : Paid fees f eps (op.fee ε (par).guard T) v w)
      (writer : NativeMountedMemoryWriters.Record fees f eps η op (pay.route fees f eps op left right)) : Route u w (ids++[op])

theorem append {u v w left right} (start : Route fees f eps η u v left) (after : Route fees f eps η v w right) :
    Route fees f eps η u w (left++right) := by
  induction after with
  | nil => simpa only [List.append_nil] using start
  | turn before same pay ih => exact .turn ih same pay
  | row before op l r pay writer ih => simpa only [List.append_assoc] using (Route.row ih op l r pay writer)

variable (e : Entry q limit p index ε)
local notation "rows" => e.out.base.cache.short
local notation "demand" => fun k : Fin (rows).length => ((rows).get k).demand

theorem local_word {u v ids} (w : NativeMountedMemoryWord.Walk fees f eps η e u v ids) :
    Route fees f eps η u v (ids.map demand) := by
  induction w with
  | nil => exact .nil _
  | turn before same pay ih => exact .turn ih (congrArg (fun x => basis (role q x)) same) pay
  | write k a b pay writer before ih =>
    simp only [List.map_append,List.map_singleton]
    exact .row ih _ ((rows).get k).fromRole ((rows).get k).toRole pay writer

variable (selected : NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical)→Prop)
local notation "allowed" => NativeOldRegistration.Rows fibers ε (par).guard T selected
local notation "spell" => NativeMountedMemoryLifts.Letters (fun e : Request_ => e.row fibers ε (par).guard T) allowed

theorem interpret {u v ops} (path : Route fees f eps η u v ops) {src dst : NativeRoles.Address N}
    {word : Addresses.Word allowed src dst} (reads : spell src ops.reverse word) :
    ∃j≤seat v,Addresses.Lift (seat u) word j := by
  induction path generalizing dst with
  | nil => cases reads;exact ⟨_,le_rfl,rfl⟩
  | turn prev same pay ih =>
    obtain ⟨j,cap,work⟩ := ih reads
    refine ⟨j,?_,work⟩
    exact Nat.le_trans cap (NativeMountedMemoryLifts.order fees f eps pay same)
  | row prev op l r pay writer ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at reads
    cases reads
    rename_i before
    obtain ⟨j,cap,work⟩ := ih before
    have move := NativeMountedMemoryLifts.original fees f eps op l r pay
    exact ⟨_,le_rfl,j,work,(op.row fibers ε (par).guard T).earlier cap move⟩

end UndirectedSSSP.NativeMountedMemoryRoutes
