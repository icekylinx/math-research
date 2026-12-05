import NativeOrdinaryOriginalOutputChecked
import NativeLargeSubatomGraph

/-! The rooted auxiliary instance of the large shell is evaluated by the
distributed small-branch solver and read directly by the large gate compiler. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeRootedCoordinates
open scoped NNReal
open NativeSmallBranchInput (Input Result)
open NativeLargePivots (Stage)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)

def solved {n m h : Nat} (P : Input n m h) : Result P :=
  ⟨NativeOrdinaryOutputAgenda.labels P,fun x =>
    (NativeOrdinaryDueAnswers.shortest P x).symm ▸ NativeBranchDispatch.exact P x⟩

variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)

def rooted := solved (NativeAuxiliaryForest.input p pos)

theorem read (x) : (rooted p pos).labels.get x=(NativeOrdinaryOutputAgenda.labels
    (NativeAuxiliaryForest.input p pos)).get x := rfl

theorem numbered (x) :
    (NativeOrdinaryOriginalOutput.tree (NativeAuxiliaryForest.input p pos)).labels.get x=
      some ((rooted p pos).labels.get x) := NativeOrdinaryOriginalOutput.read _ x

end UndirectedSSSP.NativeLargeRootedCoordinates
