import NativeOrdinaryOriginalOutput
import NativeOrdinaryDueAnswers

/-! Correctness of original-edge recovery after exactness of the distributed labels. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOriginalOutput
open scoped NNReal
open NativeSmallBranchInput (Input)
variable {n m h : Nat} (P : Input n m h)

theorem correct : TightTreeRecovery.LabelsCorrect P.edges P.source (result P) := by
  constructor
  · intro x d found
    rw [read,NativeOrdinaryDueAnswers.shortest P x] at found
    exact (Option.some.inj found) ▸ NativeBranchDispatch.exact P x
  · intro x _ _
    exact ⟨_,read P x⟩

theorem checked : OutputChecker.check (tree P) P.source=true :=
  TightTreeRecovery.finish_checked (correct P) le_antisymm

end UndirectedSSSP.NativeOrdinaryOriginalOutput
