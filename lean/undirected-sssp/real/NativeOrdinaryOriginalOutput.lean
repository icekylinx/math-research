import NativeOrdinaryPublishedLabels
import TightTreeRecovery

/-! Build the original-edge output from the labels published by the distributed run. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOriginalOutput
open scoped NNReal
open NativeSmallBranchInput (Input)
variable {n m h : Nat} (P : Input n m h)

def result : Vector (Option ℝ≥0) n :=
  Vector.ofFn (fun x => some ((NativeOrdinaryOutputAgenda.labels P).get x))

theorem read (x : Fin n) : (result P).get x=some ((NativeOrdinaryOutputAgenda.labels P).get x) :=
  Vector.getElem_ofFn x.isLt

def tree : OutputChecker.Arrays n m ℝ≥0 := TightTreeRecovery.finish P.edges P.source (result P)

theorem labels : (tree P).labels=result P := rfl

theorem reached (x : Fin n) (d : ℝ≥0) (reported : (result P).get x=some d) :
    OriginalOutput.OriginalWalk (OriginalSSSP.Graph P.edges) P.source x d := by
  rw [read] at reported
  exact (Option.some.inj reported) ▸ NativeOrdinaryOutputAgenda.attained P x

theorem zero_radius (x : Fin n) (silent : NativeSmallBranchMetrics.radius P x=0) :
    (result P).get x=some 0 := by
  rw [read,NativeOrdinaryOutputAgenda.terminal P x silent]

theorem recovery_work :
    let rows := (OriginalRows.build P.edges).get
    let r := TightTreeRecovery.treeRun P.edges rows P.source (result P)
    r.pops+TightTreeRecovery.nativeTests rows r+r.scans+r.records.length+2*n≤6*m+3*n+1 :=
  TightTreeRecovery.finish_recovery_charge P.edges P.source (result P)

end UndirectedSSSP.NativeOrdinaryOriginalOutput
