import NativeScopedGraftInduction

/-! Exact output on the original graph from the capped physical forest's final
bank. The preprocessor, copied writes, exterior seeds and induced-body sweep
all refer to the same source quotient. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeScopedGraftSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeSoftBodyIndexedRoots (run)
open NativeCopiedRows (Copy)
open PhysicalBusiness (Body)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat) (compare : DecidableLE ℝ)

theorem seed (p : NativeGroupedSolve.Parameters) (f : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q f)) :
    (run q p f δ ε slot compare).book.physical.direct (raw q p f δ ε slot).source=some 0 :=
  (NativeSoftSourceSeed.actual (q:=q) (p:=p) (D:=f) (δ:=δ) (ε:=ε) (slot:=slot) compare).1

local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "execution" => run q P D delta epsilon 0 compare

private theorem recover (p : NativeGroupedSolve.Parameters) (f : Forest N) (δ ε : ℝ) (slot : Fin (capacity q f))
    (history : NativeCopiedReceipts.Local (NativeCopiedReceipts.compiled (NativeMemoryProgram.program q p f δ ε slot))
      (run q p f δ ε slot compare).book q.source (geometry q p).owner.get (NativeCopiedBoundary.label q)) :
    NativeCopiedOutput.Reached (c:=2*capacity q f) (edges:=E) (s:=q.source) (owner:=(geometry q p).owner.get)
      (run q p f δ ε slot compare).book.physical := by
  have positiveEdge (i) : 0<((E).get i).weight := by simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  exact (history.reached positiveEdge (run q p f δ ε slot compare).final_valid.1 (run q p f δ ε slot compare).final_valid.2
    (sourceSlot:=NativeMemoryCopies.pack slot 0) (seed q compare p f δ ε slot)).2

theorem reached : NativeCopiedOutput.Reached (c:=2*capacity q D) (edges:=E) (s:=q.source) (owner:=(G).owner.get) (execution).book.physical :=
  recover q compare P D delta epsilon 0 (NativeScopedGraftInduction.local_receipts q limit compare)

private def recoverFinal (p : NativeGroupedSolve.Parameters) (f : Forest N) (δ ε : ℝ) (slot : Fin (capacity q f)) : OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q f) E (geometry q p).owner.get
    (run q p f δ ε slot compare).book.physical))

private theorem recoverChecked (p : NativeGroupedSolve.Parameters) (f : Forest N) (δ ε : ℝ) (slot : Fin (capacity q f))
    (covered : NativeCopiedOutput.Reached (c:=2*capacity q f) (edges:=E) (s:=q.source)
      (owner:=(geometry q p).owner.get) (run q p f δ ε slot compare).book.physical) :
    OutputChecker.check (recoverFinal q compare p f δ ε slot) s=true :=
  NativeCopiedOutput.original_checked (c:=2*capacity q f) q (geometry q p).owner.get
    (run q p f δ ε slot compare).book.physical (run q p f δ ε slot compare).final_valid.1 covered

def finish : OutputChecker.Arrays n m ℝ≥0 := recoverFinal q compare P D delta epsilon 0

theorem checked : OutputChecker.check (finish q limit compare) s=true :=
  recoverChecked q compare P D delta epsilon 0 (reached q limit compare)

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  finish (ExecutableFrontend.sourceMask es s).quotient limit compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit compare) s=true := checked (ExecutableFrontend.sourceMask es s).quotient limit compare

end UndirectedSSSP.NativeScopedGraftSolve
