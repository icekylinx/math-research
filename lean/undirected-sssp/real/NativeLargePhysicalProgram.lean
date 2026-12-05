import NativeLargeRootedCoordinates
import NativeLargeShellDispatch
import NativeLargeDiscovery

/-! Choose the actual two size tests before allocating the large shell.
The recursive branch shares one pivot stage, rooted answer and mounted
directory. The base branch builds only its MST merge state. -/
noncomputable section
namespace UndirectedSSSP.NativeLargePhysicalProgram
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
variable (j : Nat) (pos : ∀i,0<(es.get i).weight)
variable (C : Nat) (positive : 0<C)

structure Mounted (p : Stage es conn s j) (answers : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos)) where
  directory : Vector (Option (NativeLargeMountedPrograms.Operator (NativeLargeMailbox.Bank p pos answers)
    (NativeLargeExteriorReceipts.Deposit es s))) (4*n)

inductive Program where
  | base (mst : NativeMergeHierarchy.State n Nat ℝ)
  | shell (stage : Stage es conn s j) (answers : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input stage pos))
      (mounted : Mounted es conn s j pos stage answers)

def compile : Program es conn s j pos :=
  if NativeLocalModes.mode n j=.recursive then
    let p := NativeLargePivots.prepare es conn s j
    let answers := NativeLargeRootedCoordinates.rooted p pos
    let mounts := NativeLargeMountedPrograms.table p pos answers C positive
    .shell p answers ⟨mounts⟩
  else .base (NativeSubatomProgram.base es).state

theorem base_result (small : NativeLocalModes.mode n j≠.recursive) :
    compile es conn s j pos C positive=.base (NativeSubatomProgram.base es).state := by
  simp only [compile,ite_eq_right small]

theorem large_result (big : NativeLocalModes.mode n j=.recursive) :
    let p := NativeLargePivots.prepare es conn s j
    let answers := NativeLargeRootedCoordinates.rooted p pos
    compile es conn s j pos C positive=.shell p answers ⟨NativeLargeMountedPrograms.table p pos answers C positive⟩ := by
  simp only [compile,ite_eq_left big]

theorem base_cut (small : NativeLocalModes.mode n j≠.recursive) (allow : ℝ→Prop)
    (down : ∀{a b},a≤b → allow b → allow a) (x y : Fin n) :
    ∃mst,compile es conn s j pos C positive=.base mst ∧
      (NativeMergeHierarchy.Class mst allow x y ↔ Bottleneck.Path
        (fun u v => ∃i,LocalArms.Uses es u i v ∧ allow ((es.get i).weight:ℝ)) x y) :=
  ⟨_,base_result es conn s j pos C positive small,NativeSubatomProgram.base_cut es allow down x y⟩

end UndirectedSSSP.NativeLargePhysicalProgram
