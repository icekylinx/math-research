import NativeAssignedGraftSolve
import NativeSoftBodyReplayProjection

/-! The output checker reads the retained replaying execution itself.
Equality of its actual opened entries and final physical book transports
the assigned-layout correctness proof to this implemented execution. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedReplaySolve
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (capacity)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
variable (routing : NativeAssignedGraftChoice.Routing q limit) (compare : DecidableLE ℝ)

def execute := NativeSoftBodyReplayAgenda.run q P D (cfg) routing compare

theorem archive :
    (execute q limit routing compare).opened=(NativePreparedQuotedAgenda.run q P D (cfg) routing compare).opened ∧
    (execute q limit routing compare).book=(NativePreparedQuotedAgenda.run q P D (cfg) routing compare).book :=
  NativeSoftBodyReplayProjection.same q P D (cfg) routing compare

def finish : OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (c:=2*capacity q D)
    (HardeningPipeline.edges q.numerical) (geometry q P).owner.get
    (execute q limit routing compare).book.physical))

theorem result : finish q limit routing compare=NativeAssignedGraftSolve.finish q limit routing compare := by
  unfold finish
  rw [(archive q limit routing compare).2]
  rfl

theorem checked : OutputChecker.check (finish q limit routing compare) s=true := by
  rw [result]
  exact NativeAssignedGraftSolve.checked q limit routing compare

theorem replay_ledger :
    let out := execute q limit routing compare
    out.carry.delivered+NativeSoftBodyReplayCalendar.stock out.carry.index.calendar=out.carry.index.calendar.placed ∧
      out.carry.index.calendar.placed≤out.carry.index.visits ∧ out.carry.index.calendar.inspected≤(D).count :=
  NativeSoftBodyReplayAgenda.charged q P D (cfg) routing compare

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
    (routing : NativeAssignedGraftSolve.Routing es s limit) (compare : DecidableLE ℝ) :
    OutputChecker.Arrays n m ℝ≥0 :=
  finish (ExecutableFrontend.sourceMask es s).quotient limit routing compare

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
    (routing : NativeAssignedGraftSolve.Routing es s limit) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s limit routing compare) s=true :=
  checked (ExecutableFrontend.sourceMask es s).quotient limit routing compare

end UndirectedSSSP.NativeAssignedReplaySolve
