import NativeQuotedGraftSolve
import NativeRetainedQuotedAgenda

/-! Recover original distances and predecessor edges from the retained
physical store for any prepared family of per-root itinerary quotes. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRetainedQuotedSolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Forest capacity)
open NativeGraftPassivePrices (delta epsilon positive)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient)

section Generic
variable (p : NativeGroupedSolve.Parameters) (f : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q f))
variable (routing : NativeQuotedRouting.Family q p f δ ε slot) (compare : DecidableLE ℝ)

def recover : OutputChecker.Arrays n m ℝ≥0 :=
  let result := NativeRetainedQuotedAgenda.run q p f δ ε slot routing compare
  let addr := NativeCopiedForest.addressing (NativeMemoryRegistration.raw q p f δ ε slot).source
  let body := {result.book.physical with bank:=result.carry.storage.view addr}
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q f) (HardeningPipeline.edges q.numerical)
    (NativeGroupedSolve.geometry q p).owner.get body))

theorem recover_eq :
    recover q p f δ ε slot routing compare=NativeQuotedGraftSolve.recoverFinal q p f δ ε slot routing compare := by
  let out := NativeRetainedQuotedAgenda.run q p f δ ε slot routing compare
  let addr := NativeCopiedForest.addressing (NativeMemoryRegistration.raw q p f δ ε slot).source
  have store : out.carry.storage.view addr=out.book.physical.bank := out.valid.base.1
  have book : out.book=(NativeQuotedForestAgenda.run q p f δ ε slot routing compare).book :=
    (NativeRetainedQuotedAgenda.actual q p f δ ε slot routing compare).2.1
  unfold NativeQuotedGraftSolve.recoverFinal
  change NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q f)
    (HardeningPipeline.edges q.numerical) (NativeGroupedSolve.geometry q p).owner.get
    {out.book.physical with bank:=out.carry.storage.view addr}))=_
  rw [store,book]
end Generic

variable (limit : NativeGraftWords.ServiceForest)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
variable (compare : DecidableLE ℝ)

def finish : OutputChecker.Arrays n m ℝ≥0 := recover q P D delta epsilon 0 routing compare

theorem checked : OutputChecker.check (finish q limit routing compare) s=true := by
  rw [finish,recover_eq]
  exact NativeQuotedGraftSolve.checked q limit routing compare

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : NativeGraftWords.ServiceForest)
    (routing : NativeQuotedGraftSolve.Routing es s limit) (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  finish (ExecutableFrontend.sourceMask es s).quotient limit routing compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : NativeGraftWords.ServiceForest)
    (routing : NativeQuotedGraftSolve.Routing es s limit) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit routing compare) s=true :=
  checked (ExecutableFrontend.sourceMask es s).quotient limit routing compare

end UndirectedSSSP.NativeRetainedQuotedSolve
