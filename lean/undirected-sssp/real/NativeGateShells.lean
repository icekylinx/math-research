import NativeWideOrder

/-! The literal wide-shell rank bounds a state between its actual incoming
and outgoing seed states. The factor is independent of the path length,
including changes of component origins and zero shell coordinates. -/
noncomputable section
namespace UndirectedSSSP.NativeGateShells
open LocalCopies
open NativeWideOrder (score rank)
variable {n : Nat} (g : Mesh n)

theorem score_nonnegative (c : Copy n) : 0≤score g c := by
  unfold score
  split
  · rfl
  · exact mul_nonneg (g.basePositive _).le (pow_nonneg (zero_le_one.trans g.one) _)

theorem memory_bounds (c : Copy n) :
    g.radius c.site≤score g c*g.factor^2 ∧ score g c≤g.radius c.site*g.factor := by
  by_cases zero : g.radius c.site=0
  · simp [score,zero]
  · obtain ⟨lo,hi⟩ := NativeWideOrder.memory_bounds g c (lt_of_le_of_ne (g.nonnegative _) (Ne.symm zero))
    exact ⟨lo.le,hi⟩

theorem inward_score {a b : Copy n} (order : rank g a≤rank g b) (mode : b.phase=.inward) :
    score g b≤score g a := by
  cases source : a.phase
  · simp only [rank,source,mode] at order
    obtain lt | ⟨_,same⟩ := Prod.Lex.toLex_le_toLex.mp order
    · exact (Nat.lt_irrefl _ lt).elim
    · exact neg_le_neg_iff.mp same
  · simp only [rank,source,mode] at order
    obtain lt | ⟨same,_⟩ := Prod.Lex.toLex_le_toLex.mp order <;> omega

theorem outward_score {a b : Copy n} (order : rank g a≤rank g b) (mode : a.phase=.outward) :
    score g a≤score g b := by
  cases target : b.phase
  · simp only [rank,target,mode] at order
    obtain lt | ⟨same,_⟩ := Prod.Lex.toLex_le_toLex.mp order <;> omega
  · simp only [rank,target,mode] at order
    obtain lt | ⟨_,same⟩ := Prod.Lex.toLex_le_toLex.mp order
    · exact (Nat.lt_irrefl _ lt).elim
    · exact same

/-- Both witnesses meet this very state. At an inward state its first
witness controls the shell; at an outward state its last witness does. -/
theorem sandwiched {a x b : Copy n} (before : rank g a≤rank g x) (after : rank g x≤rank g b) :
    g.radius x.site≤g.factor^3*max (g.radius a.site) (g.radius b.site) := by
  have selected : score g x≤max (g.radius a.site) (g.radius b.site)*g.factor := by
    cases mode : x.phase
    · exact (inward_score g before mode).trans ((memory_bounds g a).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans g.one)))
    · exact (outward_score g after mode).trans ((memory_bounds g b).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans g.one)))
  calc
    _ ≤ score g x*g.factor^2 := (memory_bounds g x).1
    _ ≤ (max (g.radius a.site) (g.radius b.site)*g.factor)*g.factor^2 :=
      mul_le_mul_of_nonneg_right selected (sq_nonneg _)
    _ = _ := by ring

end UndirectedSSSP.NativeGateShells
