import NativeLargeSecondTest

/-! Radial subwords in the large bounded-distortion instance use only
the prices of their own correcting pivot walks. The exact auxiliary
labels bound the two physical arms. Their combination excludes an
interior peak on every contiguous part of each protected word. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeNoPeak
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeOwnerPaths (host)
open NativeLargePrices (entries radial)
open NativeAuxiliaryCoordinates (values)
open OriginalOutput (OriginalWalk)
open LocalArms (Price Uses)
open LocalWords (Protected)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

theorem step {i : Fin m} {u v} (used : Uses es u i v) (eligible : (radial p pos).get i=true) :
    ∃d,OriginalWalk (OriginalSSSP.Graph es) (host p u) (host p v) d ∧
      2*(2:ℝ)^j*(d:ℝ)≤Price es i := by
  obtain ⟨live,price⟩ := (NativeLargePrices.eligible p pos i).mp eligible
  obtain ⟨d,walk,bound⟩ := NativeLargeSecondTest.oriented p pos used live
  have paid := (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ≥0)≤2^(j+1))).trans price
  rw [pow_succ,mul_comm ((2:ℝ≥0)^j) 2] at paid
  exact ⟨d,walk,by exact_mod_cast paid⟩

variable (v : Nat → Fin n) (id : Nat → Fin m) {N : Nat}
variable (used : ∀ i<N,Uses es (v i) (id i) (v (i+1)))
variable (eligible : ∀ i<N,(radial p pos).get (id i)=true)

include used eligible in
theorem span (a k : Nat) (within : a+k≤N) :
    ∃d,OriginalWalk (OriginalSSSP.Graph es) (host p (v a)) (host p (v (a+k))) d ∧
      2*(2:ℝ)^j*(d:ℝ)≤RadialPaths.total (fun i => Price es (id i)) a k := by
  induction k with
  | zero => exact ⟨0,.nil,by simp [RadialPaths.total]⟩
  | succ k ih =>
    obtain ⟨d,left,paid⟩ := ih (by omega)
    obtain ⟨t,right,cost⟩ := step p pos (used (a+k) (by omega)) (eligible (a+k) (by omega))
    exact ⟨d+t,left.append right,by simpa only [NNReal.coe_add,mul_add,RadialPaths.total] using add_le_add paid cost⟩

include used eligible in
theorem climb (a k : Nat) (within : a+k≤N) : ((values p pos out).get (v (a+k)):ℝ)≤
    ((values p pos out).get (v a):ℝ)+2*RadialPaths.total (fun i => Price es (id i)) a k := by
  induction k with
  | zero => simp [RadialPaths.total]
  | succ k ih =>
    have pre := ih (by omega)
    have next := NNReal.coe_le_coe.mpr (NativeAuxiliaryCoordinates.adjacent p pos out (eligible (a+k) (by omega)) (used (a+k) (by omega)))
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at next
    change ((values p pos out).get (v (a+(k+1))):ℝ)≤((values p pos out).get (v (a+k)):ℝ)+2*Price es (id (a+k)) at next
    change _ ≤ _+2*(RadialPaths.total _ a k+Price es (id (a+k)))
    exact next.trans ((add_le_add pre (le_refl (2*Price es (id (a+k))))).trans_eq (by ring))

include used eligible in
theorem length {C : ℝ} (covered : C≤2^j) (selected : Protected es v id N C) (a k : Nat) (within : a+k≤N) :
    RadialPaths.total (fun i => Price es (id i)) a k≤2*(2:ℝ)^j*
      (((values p pos out).get (v a):ℝ)+((values p pos out).get (v (a+k)):ℝ)) := by
  obtain ⟨d,links,paid⟩ := span p pos v id used eligible a k within
  obtain ⟨x,left,entry⟩ := NativeAuxiliaryCoordinates.arm p pos out (v a)
  obtain ⟨y,right,exit_⟩ := NativeAuxiliaryCoordinates.arm p pos out (v (a+k))
  have truePath := ((ZeroContraction.reverse_walk entry).append links).append exit_
  have opt := selected a k within _ (NativePlanningWords.weighted truePath)
  have lim := opt.trans (mul_le_mul_of_nonneg_right covered (x+d+y).coe_nonneg)
  have arms := add_le_add (NNReal.coe_le_coe.mpr left) (NNReal.coe_le_coe.mpr right)
  have scaled := mul_le_mul_of_nonneg_left arms (by positivity : (0:ℝ)≤2^j)
  simp only [NNReal.coe_add] at lim
  linarith

include used eligible in
theorem peaks {C : ℝ} (covered : C≤2^j) (selected : Protected es v id N C) :
    MultiGrid.NoPeak (fun i => ((values p pos out).get (v i):ℝ)) ((2:ℝ)^(j+6)) N := by
  intro a mid z left right within
  let total := RadialPaths.total (fun i => Price es (id i)) a
  have mono : Monotone total := by
    apply monotone_nat_of_le_succ
    intro k
    change total k≤total k+Price es (id (a+k))
    exact le_add_of_nonneg_right (es.get (id (a+k))).weight.coe_nonneg
  have atMid : a+(mid-a)=mid := by omega
  have atEnd : a+(z-a)=z := by omega
  have higher := climb p pos out v id used eligible a (mid-a) (by omega)
  rw [atMid] at higher
  change _≤_+2*total (mid-a) at higher
  have cost := length p pos out v id used eligible covered selected a (z-a) (by omega)
  rw [atEnd] at cost
  change total (z-a)≤_ at cost
  have smaller := mono (show mid-a≤z-a by omega)
  let cap := max ((values p pos out).get (v a):ℝ) ((values p pos out).get (v z):ℝ)
  have l : ((values p pos out).get (v a):ℝ)≤cap := le_max_left _ _
  have r : ((values p pos out).get (v z):ℝ)≤cap := le_max_right _ _
  have pair := mul_le_mul_of_nonneg_left (add_le_add l r) (by positivity : (0:ℝ)≤2*(2:ℝ)^j)
  have nonneg : 0≤cap := ((values p pos out).get (v a)).coe_nonneg.trans l
  have one : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have absorb := mul_le_mul_of_nonneg_right one nonneg
  change _≤2^(j+6)*cap
  rw [pow_add]
  norm_num
  linarith

end UndirectedSSSP.NativeLargeNoPeak
