import NativeAssignedGraftInduction
import NativePreparedQuotedSource

/-! Exact output from the actual normalized execution with independently
prepared, certified per-root path quotes.  The quote family is an input to
the execution itself, including its compiled payments and clock widths. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedGraftSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePreparedQuotedLayout (raw)
open NativeGraftPassivePrices (delta epsilon positive)
open NativePreparedQuotedAgenda (run)
open NativeCopiedRows (Copy)
open PhysicalBusiness (Body)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient)

section Generic
variable (p : NativeGroupedSolve.Parameters) (f : Forest q.addresses.size)
  (config : NativePreparedQuotedLayout.Configuration q p f)
  (routing : NativePreparedQuotedRouting.Family q p f config)
  (compare : DecidableLE ℝ)

theorem seed :
    (run q p f config routing compare).book.physical.direct (raw q p f config).source=some 0 :=
  (NativePreparedQuotedSource.actual (q:=q) (p:=p) (D:=f) (cfg:=config)
    (routing:=routing) compare).1

private theorem recover
    (history : NativeCopiedReceipts.Local (NativeCopiedReceipts.compiled (raw q p f config))
      (run q p f config routing compare).book q.source (geometry q p).owner.get (NativeCopiedBoundary.label q)) :
    NativeCopiedOutput.Reached (c:=2*capacity q f) (edges:=HardeningPipeline.edges q.numerical)
      (s:=q.source) (owner:=(geometry q p).owner.get) (run q p f config routing compare).book.physical := by
  have positiveEdge (i) : 0<((HardeningPipeline.edges q.numerical).get i).weight := by
    simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  exact (history.reached positiveEdge
    (run q p f config routing compare).final_valid.1
    (run q p f config routing compare).final_valid.2
    (sourceSlot:=config.sourceSlot) (seed q p f config routing compare)).2

def recoverFinal : OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q f)
    (HardeningPipeline.edges q.numerical) (geometry q p).owner.get
    (run q p f config routing compare).book.physical))

private theorem recoverChecked
    (covered : NativeCopiedOutput.Reached (c:=2*capacity q f) (edges:=HardeningPipeline.edges q.numerical)
      (s:=q.source) (owner:=(geometry q p).owner.get) (run q p f config routing compare).book.physical) :
    OutputChecker.check (recoverFinal q p f config routing compare) s=true :=
  NativeCopiedOutput.original_checked (c:=2*capacity q f) q (geometry q p).owner.get
    (run q p f config routing compare).book.physical
    (run q p f config routing compare).final_valid.1 covered
end Generic

variable (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
variable (routing : NativeAssignedGraftChoice.Routing q limit)
variable (compare : DecidableLE ℝ)

theorem reached :
    NativeCopiedOutput.Reached (c:=2*capacity q D) (edges:=HardeningPipeline.edges q.numerical)
      (s:=q.source) (owner:=(geometry q P).owner.get)
      (run q P D (cfg) routing compare).book.physical :=
  recover q P D (cfg) routing compare
    (NativeAssignedGraftInduction.local_receipts q limit routing compare)

def finish : OutputChecker.Arrays n m ℝ≥0 :=
  recoverFinal q P D (cfg) routing compare

theorem checked : OutputChecker.check (finish q limit routing compare) s=true :=
  recoverChecked q P D (cfg) routing compare (reached q limit routing compare)

abbrev Routing (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) :=
  NativeAssignedGraftChoice.Routing (ExecutableFrontend.sourceMask es s).quotient limit

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
    (routing : Routing es s limit) (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  finish (ExecutableFrontend.sourceMask es s).quotient limit routing compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
    (routing : Routing es s limit) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit routing compare) s=true :=
  checked (ExecutableFrontend.sourceMask es s).quotient limit routing compare

end UndirectedSSSP.NativeAssignedGraftSolve
