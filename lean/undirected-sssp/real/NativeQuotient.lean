import NativeRootLayout
import HardeningPipeline
import EndToEndOutput

/-! The actual positive quotient supplies the reference native root graph.
A native label vector on that graph can be lifted through the cached address
map and recovered on the original edge IDs. -/

namespace UndirectedSSSP.NativeQuotient

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask fixedPoints)
open OriginalOutput

variable {n m : Nat} [DecidableEq ℝ≥0]
variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

theorem numerical_record (q : mask.Quotient) :
    NativeGrid.record (HardeningPipeline.edges q.numerical) = q.numerical := by
  funext i
  unfold NativeGrid.record
  rw [HardeningPipeline.edges_get]

/-- Every numbered edge of this root comes from a retained original input ID. -/
noncomputable def input (q : mask.Quotient) (marked : Fin q.addresses.size → Bool) :
    NativeRootLayout.Input q.addresses.size q.packed.size where
  edges := HardeningPipeline.edges q.numerical
  source := q.source
  marked := marked
  connected := by
    change TruncatedPrim.Connected (TruncatedPrim.tagged (NativeGrid.record
      (HardeningPipeline.edges q.numerical)))
    rw [numerical_record]
    exact q.numerical_connected
  positive i := by
    rw [HardeningPipeline.edges_get]
    exact pos_iff_ne_zero.mpr (q.numerical_nonzero i)

theorem graph_eq (q : mask.Quotient) (marked : Fin q.addresses.size → Bool) :
    OriginalSSSP.Graph (input q marked).edges = q.graph := by
  funext i
  rw [q.numerical_row]
  change some ((HardeningPipeline.edges q.numerical).get i) = _
  rw [HardeningPipeline.edges_get]

def liftSize (q : mask.Quotient) (labels : Vector (Option ℝ≥0) q.addresses.size) :
    Vector (Option ℝ≥0) (fixedPoints mask.projection).length :=
  labels.cast q.addresses.size_eq

omit [DecidableEq ℝ≥0] in
private theorem transfer_packed {a b e : Nat}
    (h : a = b) (g : Graph (Fin a) ℝ≥0 (Fin e)) (r : Fin a)
    (labels : Vector (Option ℝ≥0) b)
    (given : ∀ v, ∃ d, labels.get v = some d ∧
      IsDistance (h ▸ g : Graph (Fin b) ℝ≥0 (Fin e)) (h ▸ r) v d) :
    ∀ v, ∃ d, (labels.cast h.symm).get v = some d ∧ IsDistance g r v d := by
  subst b
  exact given

/-- Attained labels produced on the actual native root suffice for the
original-index output, including vertices outside the source component. -/
theorem compactLabels_of_root (q : mask.Quotient) (marked : Fin q.addresses.size → Bool)
    (labels : Vector (Option ℝ≥0) q.addresses.size)
    (exactLabels : ∀ v, ∃ d, labels.get v = some d ∧
      IsDistance (OriginalSSSP.Graph (input q marked).edges) (input q marked).source v d) :
    EndToEndOutput.CompactLabels mask (liftSize q labels) := by
  apply EndToEndOutput.compactLabels_of_packed mask q.packed
  have exactGraph := exactLabels
  have src : (input q marked).source = (q.addresses.size_eq.symm ▸ mask.addresses.owner s) := by
    change q.source = _
    unfold SourceMask.Quotient.source
    have own := congrArg (fun a : ExecutableFrontend.Dense mask.projection => a.owner s) q.addresses_eq
    rw [own]
  rw [graph_eq q marked,src] at exactGraph
  exact transfer_packed q.addresses.size_eq.symm q.packed.graph (mask.addresses.owner s) labels exactGraph

def finish [DecidableLE ℝ≥0] (q : mask.Quotient)
    (labels : Vector (Option ℝ≥0) q.addresses.size) :=
  EndToEndOutput.finishWith mask q.addresses (liftSize q labels)

theorem finish_checked [DecidableLE ℝ≥0] (q : mask.Quotient)
    (marked : Fin q.addresses.size → Bool) (labels : Vector (Option ℝ≥0) q.addresses.size)
    (exactLabels : ∀ v, ∃ d, labels.get v = some d ∧
      IsDistance (OriginalSSSP.Graph (input q marked).edges) (input q marked).source v d) :
    OutputChecker.check (finish q labels) s = true :=
  EndToEndOutput.finishWith_checked mask q.addresses q.addresses_eq
    (compactLabels_of_root q marked labels exactLabels) le_antisymm

end UndirectedSSSP.NativeQuotient
