import NativeQuotedGraftInduction

/-! Exact output from the actual normalized execution with independently
prepared, certified per-root path quotes.  The quote family is an input to
the execution itself, including its compiled payments and clock widths. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeQuotedGraftSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeQuotedForestAgenda (run)
open NativeCopiedRows (Copy)
open PhysicalBusiness (Body)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient)

section Generic
variable (p : NativeGroupedSolve.Parameters) (f : Forest q.addresses.size) (δ ε : ℝ)
  (slot : Fin (capacity q f)) (routing : NativeQuotedRouting.Family q p f δ ε slot)
  (compare : DecidableLE ℝ)

theorem seed :
    (run q p f δ ε slot routing compare).book.physical.direct (raw q p f δ ε slot).source=some 0 :=
  (NativeQuotedSourceSeed.actual (q:=q) (p:=p) (D:=f) (δ:=δ) (ε:=ε) (slot:=slot)
    (routing:=routing) compare).1

private theorem recover
    (history : NativeCopiedReceipts.Local (NativeCopiedReceipts.compiled (NativeMemoryProgram.program q p f δ ε slot))
      (run q p f δ ε slot routing compare).book q.source (geometry q p).owner.get (NativeCopiedBoundary.label q)) :
    NativeCopiedOutput.Reached (c:=2*capacity q f) (edges:=HardeningPipeline.edges q.numerical)
      (s:=q.source) (owner:=(geometry q p).owner.get) (run q p f δ ε slot routing compare).book.physical := by
  have positiveEdge (i) : 0<((HardeningPipeline.edges q.numerical).get i).weight := by
    simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  exact (history.reached positiveEdge
    (run q p f δ ε slot routing compare).final_valid.1
    (run q p f δ ε slot routing compare).final_valid.2
    (sourceSlot:=NativeMemoryCopies.pack slot 0) (seed q p f δ ε slot routing compare)).2

def recoverFinal : OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q f)
    (HardeningPipeline.edges q.numerical) (geometry q p).owner.get
    (run q p f δ ε slot routing compare).book.physical))

private theorem recoverChecked
    (covered : NativeCopiedOutput.Reached (c:=2*capacity q f) (edges:=HardeningPipeline.edges q.numerical)
      (s:=q.source) (owner:=(geometry q p).owner.get) (run q p f δ ε slot routing compare).book.physical) :
    OutputChecker.check (recoverFinal q p f δ ε slot routing compare) s=true :=
  NativeCopiedOutput.original_checked (c:=2*capacity q f) q (geometry q p).owner.get
    (run q p f δ ε slot routing compare).book.physical
    (run q p f δ ε slot routing compare).final_valid.1 covered
end Generic

variable (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
variable (compare : DecidableLE ℝ)

theorem reached :
    NativeCopiedOutput.Reached (c:=2*capacity q D) (edges:=HardeningPipeline.edges q.numerical)
      (s:=q.source) (owner:=(geometry q P).owner.get)
      (run q P D delta epsilon 0 routing compare).book.physical :=
  recover q P D delta epsilon 0 routing compare
    (NativeQuotedGraftInduction.local_receipts q limit routing compare)

def finish : OutputChecker.Arrays n m ℝ≥0 :=
  recoverFinal q P D delta epsilon 0 routing compare

theorem checked : OutputChecker.check (finish q limit routing compare) s=true :=
  recoverChecked q P D delta epsilon 0 routing compare (reached q limit routing compare)

abbrev Routing (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : NativeGraftWords.ServiceForest) :=
  NativeQuotedRouting.Family (ExecutableFrontend.sourceMask es s).quotient
    (NativeRadialCompiler.parameters (ExecutableFrontend.sourceMask es s).quotient.addresses.size)
    (NativeGraftWords.forest (ExecutableFrontend.sourceMask es s).quotient limit delta positive)
    delta epsilon 0

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : NativeGraftWords.ServiceForest)
    (routing : Routing es s limit) (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  finish (ExecutableFrontend.sourceMask es s).quotient limit routing compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : NativeGraftWords.ServiceForest)
    (routing : Routing es s limit) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit routing compare) s=true :=
  checked (ExecutableFrontend.sourceMask es s).quotient limit routing compare

end UndirectedSSSP.NativeQuotedGraftSolve
