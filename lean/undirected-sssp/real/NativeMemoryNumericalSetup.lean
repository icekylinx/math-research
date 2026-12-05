import NativeNumericalIndexCost
import NativeMemoryTreeVolume

/-! Prepare one numerical Euler index per actual physical root and retain
the vector throughout execution. The cost sum ranges over these installed
records, including padding, and is linear in the original quotient size. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryNumericalSetup
open NativeCappedForest (ClockTree)
open NativeNumericalIndexCost (Built)
open OrderedCuts (rank)
open MarkTree (Site)
open AffordablePlacement (Container)
open scoped NNReal

def bank (count : Nat) (trees : Nat→ClockTree) : Vector Built count :=
  Vector.ofFn (fun i => NativeNumericalIndexCost.build (trees i.val))

theorem row (count : Nat) (trees : Nat→ClockTree) (i : Fin count) :
    (bank count trees).get i=NativeNumericalIndexCost.build (trees i.val) := Vector.getElem_ofFn _

def work (cached : Vector Built count) : Nat :=
  ((List.finRange count).map (fun i => (cached.get i).work)).sum

theorem bound (count : Nat) (trees : Nat→ClockTree) :
    work (bank count trees)≤280*((List.range count).map (fun i => rank.lpack (trees i))).sum := by
  have total := NativeGraftTreeVolume.sum_bound (List.finRange count)
    (fun i => ((bank count trees).get i).work) (fun i => rank.lpack (trees i.val)) 280
    (fun i _ => by rw [row];exact NativeNumericalIndexCost.bound _)
  rw [←NativeGraftInventory.range_indices count,List.map_map]
  exact total

theorem leaf (count : Nat) (trees : Nat→ClockTree) (i : Fin count) (x : Site (trees i.val)) :
    NativeSoftBodyEulerQueries.leaf ((bank count trees).get i).index (rank x)=
      NativeSoftBodyEulerWords.name 0 0 (Container.leaf x) := by
  rw [row,NativeNumericalIndexCost.exact]
  exact NativeSoftBodyEulerQueries.leaf_exact x

theorem query (count : Nat) (trees : Nat→ClockTree) (i : Fin count) (x y : Site (trees i.val)) :
    NativeSoftBodyEulerQueries.query ((bank count trees).get i).index
      (NativeClockLCA.offset x) (NativeClockLCA.offset y)=
      NativeSoftBodyEulerWords.name 0 0 (NativeVirtualRosters.lca x y) := by
  rw [row,NativeNumericalIndexCost.exact]
  exact NativeSoftBodyEulerQueries.query_exact x y

variable {n m : Nat} {es : ExecutableFrontend.InputEdges n m ℝ≥0} {s : Fin n}
  {mask : ExecutableFrontend.SourceMask es s}
  (q : mask.Quotient) (p : NativeGroupedSolve.Parameters) (limit : Nat)
  (η : ℝ≥0) (positive : 0<η) (δ ε ν : ℝ)
local notation "D" => NativeMemoryGraft.run q limit η positive

theorem actual :
    work (bank (D).count (NativeMemoryJobs.trees q p D δ ε ν))≤
      280*(104576*q.addresses.size) := by
  have preparation := bound (D).count (NativeMemoryJobs.trees q p D δ ε ν)
  have population := NativeMemoryTreeVolume.actual q p limit η positive δ ε ν
  exact preparation.trans (Nat.mul_le_mul_left 280 population)

end UndirectedSSSP.NativeMemoryNumericalSetup
