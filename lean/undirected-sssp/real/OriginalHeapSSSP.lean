import HandledBodyAssembly
import TightTreeRecovery

/-! A handled heap on the original nonnegative multigraph, followed by
tight-tree recovery with original edge IDs. This also supplies the bare
quotient label computation for the radial compiler. -/

noncomputable section
namespace UndirectedSSSP.OriginalHeapSSSP
open scoped NNReal BigOperators
open OriginalOutput (OriginalWalk)
variable {n m q : Nat}

private def rootSeed (root : Fin q) (x : Fin q) : Option ℝ≥0 :=
  if x=root then some 0 else none

private theorem seed_walk {B : OriginalSSSP.Edges q m} {root x : Fin q} {price : ℝ≥0} :
    BodyAssembly.SeedWalk (BodyAssembly.weightedRows B) (rootSeed root) x price ↔
      OriginalWalk (OriginalSSSP.Graph B) root x price := by
  constructor
  · intro path
    induction path with
    | @start v p seed =>
      unfold rootSeed at seed
      split at seed
      · rename_i equal
        subst v
        have z := Option.some.inj seed
        subst p
        exact .nil
      · contradiction
    | step _ row ih =>
      obtain ⟨i,incidence⟩ := (BodyAssembly.weightedRows_match B _ _ _).mp row
      exact .snoc ih incidence trivial
  · intro path
    induction path with
    | nil => exact .start (by simp [rootSeed])
    | snoc _ row _ ih =>
      exact .step ih ((BodyAssembly.weightedRows_match B _ _ _).mpr ⟨_,row⟩)

def labels (edges : OriginalSSSP.Edges n m) (source : Fin n) : Vector (Option ℝ≥0) n :=
  HandledBodyDijkstra.solve (BodyAssembly.weightedRows edges) (rootSeed source)

theorem labels_correct (edges : OriginalSSSP.Edges n m) (source : Fin n) :
    TightTreeRecovery.LabelsCorrect edges source (labels edges source) := by
  have good := HandledBodyAssembly.local_exact
    (BodyAssembly.weightedRows edges) (rootSeed source)
  constructor
  · intro v d label
    obtain ⟨attained,least⟩ := good.1 label
    exact ⟨seed_walk.mp attained, fun _ p => least (seed_walk.mpr p)⟩
  · intro v d path
    cases found : (labels edges source).get v with
    | some a => exact ⟨a,rfl⟩
    | none => exact False.elim ((good.2 v |>.mp found) ⟨d,seed_walk.mpr path⟩)


def solve (edges : OriginalSSSP.Edges n m) (source : Fin n) : OutputChecker.Arrays n m ℝ≥0 :=
  let rows := OriginalRows.build edges
  let weighted x := (rows.get x).map (fun (y,id) => (y,(edges.get id).weight))
  let result := HandledBodyDijkstra.solve weighted (rootSeed source)
  TightTreeRecovery.output edges rows.get source result

theorem checked (edges : OriginalSSSP.Edges n m) (source : Fin n) :
    OutputChecker.check (solve edges source) source=true :=
  TightTreeRecovery.finish_checked (labels_correct edges source) le_antisymm

/-- Adjacency construction and weighting, measured heap operations, and
the tight-edge scan, pops, record table and two output vector passes. -/
def work (edges : OriginalSSSP.Edges n m) (source : Fin n) : Nat :=
  let rows := (OriginalRows.build edges).get
  let seed := rootSeed source
  let weighted := BodyAssembly.weightedRows edges
  let r := TightTreeRecovery.treeRun edges rows source (labels edges source)
  let setup := (List.finRange m).length + 2*(OriginalRows.darts m).length +
    3*n + 2*(∑ x : Fin n, (rows x).length)
  setup + HandledBodyDijkstra.solveWork weighted seed +
    (r.pops + TightTreeRecovery.nativeTests rows r + r.scans + r.records.length + 2*n)

theorem work_bound (edges : OriginalSSSP.Edges n m) (source : Fin n) :
    work edges source ≤ 77*m + (48*Accounting.bits n+52)*n + 2 := by
  have counted := HandledBodyDijkstra.solveWork_le (BodyAssembly.weightedRows edges) (rootSeed source)
  rw [BodyAssembly.weightedRows_mass] at counted
  have recover := TightTreeRecovery.finish_recovery_charge edges source (labels edges source)
  have nd : (OriginalRows.darts m).length=2*m := by
    simp [OriginalRows.darts,List.length_flatMap,Nat.mul_comm]
  simp only [work,List.length_finRange,nd,OriginalRows.row_mass]
  dsimp only at recover
  unfold HeapDegreeHistory.bucketCapacity at counted
  unfold Accounting.bits
  calc
    _ ≤ (m+2*(2*m)+3*n+2*(2*m))+(31*(2*m)+(16*(3*(n.log2+1))+46)*n+1)+(6*m+3*n+1) := by omega
    _ = _ := by ring

/-- On inputs whose edge count covers the logarithmic vertex charge, the
same computation returns a checked tree with linear measured work. -/
theorem dense (edges : OriginalSSSP.Edges n m) (source : Fin n) (density : Accounting.bits n*n ≤ m) :
    OutputChecker.check (solve edges source) source=true ∧ work edges source ≤ 125*m+52*n+2 := by
  refine ⟨checked edges source,(work_bound edges source).trans ?_⟩
  have h := Nat.mul_le_mul_left 48 density
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end UndirectedSSSP.OriginalHeapSSSP
