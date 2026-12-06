import NativeQuotient
import NativeRootExact
import CertifiedLabels

/-! Checked reference execution from an arbitrary original nonnegative
weighted edge vector. The actual source quotient handles zero components
and discarded unreachable vertices before the per-node native run. -/

noncomputable section

namespace UndirectedSSSP.NativeReference

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask sourceMask)
open OriginalOutput (IsDistance Reachable UsesParent Walk)

variable {n m : Nat}

/-- Run the native positive reference problem on the source-only dense
quotient, then recover the parent edges in the original edge vector. -/
def solve (edges : InputEdges n m ℝ≥0) (source : Fin n) : OutputChecker.Arrays n m ℝ≥0 :=
  let mask := sourceMask edges source
  let quotient := mask.quotient
  let marks := fun v => decide (v = quotient.source)
  let root := NativeQuotient.input quotient marks
  NativeQuotient.finish quotient (NativeRootExact.labels root)

theorem solve_checked (edges : InputEdges n m ℝ≥0) (source : Fin n) :
    OutputChecker.check (solve edges source) source = true := by
  let mask := sourceMask edges source
  let quotient := mask.quotient
  let marks := fun v => decide (v = quotient.source)
  let root := NativeQuotient.input quotient marks
  change OutputChecker.check (NativeQuotient.finish quotient (NativeRootExact.labels root)) source = true
  apply NativeQuotient.finish_checked quotient marks
  intro v
  obtain ⟨d,h,_⟩ := root.label_covered v
  exact ⟨d,(NativeRootExact.labels_exact root v).trans h,OriginalSSSP.exact_label h⟩

theorem solve_labels (edges : InputEdges n m ℝ≥0) (source : Fin n) :
    (solve edges source).labels = (OriginalSSSP.solve edges source).labels :=
  OriginalSSSP.checked_labels_eq_reference _ source (solve_checked edges source)

/-- An unreachable vertex keeps an absent label after expansion. -/
theorem solve_unreachable (edges : InputEdges n m ℝ≥0) (source v : Fin n) :
    (solve edges source).labels.get v = none ↔ ¬ Reachable (OriginalSSSP.Graph edges) source v := by
  rw [solve_labels]
  exact OriginalSSSP.solve_infinity edges source v

/-- Every finite label attains the original minimum on the recorded
original-numbered parent edges. -/
theorem solve_exact (edges : InputEdges n m ℝ≥0) (source v : Fin n) {d : ℝ≥0}
    (label : (solve edges source).labels.get v = some d) :
    IsDistance (OriginalSSSP.Graph edges) source v d ∧
      Walk (OriginalSSSP.Graph edges) (UsesParent (solve edges source).output) source v d := by
  have valid := OutputChecker.sound (solve edges source) source (solve_checked edges source)
  exact ⟨valid.exact label, valid.attained_by_parents label⟩

end UndirectedSSSP.NativeReference
