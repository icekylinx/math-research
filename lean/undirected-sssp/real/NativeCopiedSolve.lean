import NativeCopiedForest
import NativeCopiedOutput
import NativeGroupedSolve

/-! The copied grouped solver uses the indexed native forest, then reads the
actual hard and exterior stores and finishes on the original input IDs. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedSolve

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask sourceMask)
open NativeCopiedRows (Copy Placement Registered)
open NativeCopiedForest (Job Templates)
open NativeGroupedSolve (Parameters geometry)
open PhysicalBusiness (Sound)

variable {n m c r : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n}
  {mask : SourceMask es s} {q : mask.Quotient} {params : Parameters}

structure Layout (q : mask.Quotient) (params : Parameters) (c r : Nat) where
  sourceSlot : Fin c
  placement : Placement q.addresses.size c
  permits : Registered (HardeningPipeline.edges q.numerical) c → Bool
  seeds : List Nat
  jobs : List (Job q.addresses.size c r)
  templates : ∀ job ∈ jobs, Templates (NativeRoles.table (geometry q params)) placement job.original.location.ports

def Layout.source (layout : Layout q params c r) : Copy q.addresses.size c :=
  ⟨⟨q.source,.hard⟩,layout.sourceSlot⟩

def run (compare : DecidableLE ℝ) (layout : Layout q params c r) :=
  NativeCopiedForest.start compare layout.source (NativeRoles.table (geometry q params))
    params.guard layout.placement layout.permits layout.seeds layout.jobs layout.templates layout.source

theorem run_sound (compare : DecidableLE ℝ) (layout : Layout q params c r) :
    Sound (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source Copy.site
      (run compare layout).result.output.book.physical := by
  unfold run
  rw [NativeCopiedForest.start_exact]
  have valid : Sound (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source Copy.site
      (GraphForest.initial (A := Copy q.addresses.size c) layout.source).physical :=
    PhysicalBusiness.initial_sound (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source
      Copy.site layout.source rfl
  exact (NativeRootForest.run_sound _ _ _ _ valid).1

def finish (compare : DecidableLE ℝ) (layout : Layout q params c r) :
    OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish q (Vector.ofFn (NativeCopiedOutput.answer (HardeningPipeline.edges q.numerical)
    (geometry q params).owner.get (run compare layout).result.output.book.physical))

def Reached (compare : DecidableLE ℝ) (layout : Layout q params c r) : Prop :=
  NativeCopiedOutput.Reached (edges := HardeningPipeline.edges q.numerical) (s := q.source)
    (owner := (geometry q params).owner.get) (run compare layout).result.output.book.physical

theorem checked (compare : DecidableLE ℝ) (layout : Layout q params c r) (cover : Reached compare layout) :
    OutputChecker.check (finish compare layout) s=true :=
  NativeCopiedOutput.original_checked q (geometry q params).owner.get _ (run_sound compare layout) cover

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters)
    (compare : DecidableLE ℝ) (compiler : (q : NativeGroupedSolve.Quotient es s) → Layout q params c r) :
    OutputChecker.Arrays n m ℝ≥0 := finish compare (compiler (sourceMask es s).quotient)

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters)
    (compare : DecidableLE ℝ) (compiler : (q : NativeGroupedSolve.Quotient es s) → Layout q params c r)
    (cover : ∀ q, Reached compare (compiler q)) :
    OutputChecker.check (solve es s params compare compiler) s=true :=
  checked compare _ (cover (sourceMask es s).quotient)

end UndirectedSSSP.NativeCopiedSolve
