import HandledBodyAssembly
import HardeningPipeline

/-! Apply the induced-body solver's measured cost directly to the
computed hardening geometry. -/

namespace UndirectedSSSP.NativeBodyWork

open scoped NNReal

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}

/-- The occupied compact IDs come from the very same body partition
used by the actual output assembly. -/
theorem geometry_occupied (prepared : OriginalMarks.Prepared es s k) (positive : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) :
    let geometry := HardeningPipeline.geometry prepared positive hk d hd G A multiplier scale
    ∀ j, ∃ x, geometry.owner.get x = some j := by
  let stage := HardeningPipeline.run prepared positive hk d hd G A multiplier
  let data := stage.marking
  let labels := NativeBodies.labels (HardeningPipeline.edges es) data.keep data.hard data.tags
  let dense := NativeBodies.dense (NativeBodies.sparse labels data.hard data.tags)
  exact dense.occupied

/-- The final induced-body solver fits the paper's charged body budget
on the computed partition, for arbitrary values in the exterior bank. -/
theorem geometry_work_le (prepared : OriginalMarks.Prepared es s k) (positive : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0)
    (scale : ℝ≥0 → ℝ≥0) (exterior : Fin n → Option ℝ≥0)
    (parameter : Nat) (block : 2*d ≤ Accounting.blockSize parameter) :
    let geometry := HardeningPipeline.geometry prepared positive hk d hd G A multiplier scale
    HandledBodyAssembly.assemblyWork (HardeningPipeline.edges es) exterior geometry.owner.get ≤
      152*(m+n*Accounting.L parameter) := by
  let geometry := HardeningPipeline.geometry prepared positive hk d hd G A multiplier scale
  apply HandledBodyAssembly.assemblyWork_block_le _ _ _ parameter
  · intro j
    rw [HandledBodyAssembly.bodySites_length_eq_filter]
    exact ((HardeningPipeline.geometry_body_size prepared positive hk d hd G A multiplier 0 scale j).le).trans block
  · exact geometry_occupied prepared positive hk d hd G A multiplier scale

end UndirectedSSSP.NativeBodyWork
