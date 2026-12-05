import NativeRetimeGraftSolve
import NativeRetainedRetimeAgenda

/-! Original-edge output extracted directly from the normalized retained forest's final
finite raw store. The retained transaction invariant identifies that store
with its book, and observational refinement links this particular book to
the proved soft-body execution. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeRetainedRetimeSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest capacity)
open NativeGraftPassivePrices (delta epsilon positive)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (limit : Nat) (compare : DecidableLE ℝ)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "E" => HardeningPipeline.edges q.numerical

private def recover (p : NativeGroupedSolve.Parameters) (f : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q f)) : OutputChecker.Arrays n m ℝ≥0 :=
  let result := NativeRetainedRetimeAgenda.run q p f δ ε slot compare
  let addr := NativeCopiedForest.addressing (NativeMemoryRegistration.raw q p f δ ε slot).source
  let body := {result.book.physical with bank := result.carry.storage.view addr}
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q f) (E) (NativeGroupedSolve.geometry q p).owner.get body))

private theorem recover_eq (p : NativeGroupedSolve.Parameters) (f : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q f)) :
    recover q compare p f δ ε slot = NativeRetimeGraftSolve.recoverFinal q compare p f δ ε slot := by
  let result := NativeRetainedRetimeAgenda.run q p f δ ε slot compare
  let addr := NativeCopiedForest.addressing (NativeMemoryRegistration.raw q p f δ ε slot).source
  have store : result.carry.storage.view addr=result.book.physical.bank := result.valid.base.1
  have book : result.book=(NativeRetimeForestAgenda.run q p f δ ε slot compare).book := (NativeRetainedRetimeAgenda.actual q p f δ ε slot compare).2.1
  unfold NativeRetimeGraftSolve.recoverFinal
  change NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q f) (E) (NativeGroupedSolve.geometry q p).owner.get
    {result.book.physical with bank:=result.carry.storage.view addr})) = _
  rw [store,book]

def finish := recover q compare (P) (D) delta epsilon 0

theorem finish_eq : finish q limit compare=NativeRetimeGraftSolve.finish q limit compare := recover_eq q compare (P) (D) delta epsilon 0

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :
    OutputChecker.Arrays n m ℝ≥0 := finish (ExecutableFrontend.sourceMask es s).quotient limit compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit compare) s=true := by
  unfold solve
  rw [finish_eq]
  exact NativeRetimeGraftSolve.solve_checked es s limit compare

end UndirectedSSSP.NativeRetainedRetimeSolve
