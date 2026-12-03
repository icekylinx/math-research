import OriginalSSSP
import SSSP.OutputSpecification

namespace UndirectedSSSP.OriginalSSSP

open scoped NNReal

/-- A checked original-edge output agrees with the reference solver at every vertex. -/
theorem checked_labels_eq_reference {n m : Nat} (a : OutputChecker.Arrays n m ℝ≥0)
    (s : Fin n) (passed : OutputChecker.check a s = true) :
    a.labels = (solve a.edges s).labels :=
  OutputChecker.labels_agree (fun h₁ h₂ => le_antisymm h₁ h₂)
    a (solve a.edges s) s rfl passed (solve_checked a.edges s)

end UndirectedSSSP.OriginalSSSP
