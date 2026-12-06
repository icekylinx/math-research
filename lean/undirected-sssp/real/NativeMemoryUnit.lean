import NativeGroupedSolve
import NativeBodyMemory

/-! One positive micro-unit for the native lane patches and virtual ticket
banks, chosen below both original edge weights and occupied soft radii. -/
noncomputable section
namespace UndirectedSSSP.NativeMemoryUnit
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeBodyMemory (radius)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient)
local notation "E" => HardeningPipeline.edges q.numerical

def weights := (List.finRange q.packed.size).map fun i => ((E).get i).weight.val
def floorOf (xs : List ℝ) : ℝ := xs.foldr min 1

private theorem positive_of (xs : List ℝ) (pos : ∀ x∈xs,0<x) : 0<floorOf xs := by
  induction xs with
  | nil => exact zero_lt_one
  | cons x xs ih => exact lt_min (pos x List.mem_cons_self) (ih fun y hy => pos y (List.mem_cons_of_mem _ hy))

private theorem lower {x : ℝ} {xs : List ℝ} (mem : x∈xs) : floorOf xs≤x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact min_le_left ..
    · exact (min_le_right ..).trans (ih tail)

def unit := floorOf (weights q)/1048576

theorem positive : 0<unit q := by
  apply div_pos _ (by norm_num)
  apply positive_of
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact_mod_cast (show 0<((E).get i).weight from (HardeningPipeline.edges_get q.numerical i) ▸ NativeGroupedSolve.positive q i)

theorem edge (i : Fin q.packed.size) : unit q≤((E).get i).weight.val/1048576 :=
  div_le_div_of_nonneg_right (lower (List.mem_map_of_mem (f:=fun j => ((E).get j).weight.val) (List.mem_finRange i))) (by norm_num)

theorem virtual (i : Fin q.packed.size) : unit q<((E).get i).weight.val/16 := by
  linarith only [edge q i,positive q]

private theorem last_edge {v e : Nat} {edges : OriginalMarks.Original v e} {x y : Fin v} {w : ℝ≥0}
    (walk : Hardening.Walk (OriginalMarks.Arc edges) x y w) : w=0 ∨ ∃i,(edges i).cost≤w := by
  cases walk with
  | nil => exact Or.inl rfl
  | @snoc u z total cost prior one =>
    obtain ⟨i,eq,_⟩ := one
    exact .inr ⟨i,eq ▸ le_add_self⟩

theorem soft (p : Parameters) (x : Fin q.addresses.size) (j : Fin (geometry q p).bodyCount)
    (owner : (geometry q p).owner.get x=some j) :
    unit q≤radius (geometry q p) x/1048576 := by
  have pos : 0<radius (geometry q p) x := NativeBodyMemory.fromGeometry_positive _ _ _ _ _ _ _ _ _ x j owner
  obtain ⟨v,_,walk⟩ := ((geometry q p).stage.radii.exact x).1
  rcases last_edge walk with zero | ⟨i,bound⟩
  · simp [radius,zero] at pos
  · have h := edge q i
    rw [HardeningPipeline.edges_get] at h
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast bound) (by norm_num))

end UndirectedSSSP.NativeMemoryUnit
