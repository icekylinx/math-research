import NativeWideOrder

/-! Interior points of an ordinary shell word have controlled physical
radius in terms of its two endpoint radii. The signed inward and outward
orders also cover a phase switch and zero-radius endpoints. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomShellSpan
open LocalCopies (Mesh Copy)
open NativeWideOrder (rank score)
variable {n : Nat} (g : Mesh n)

theorem middle (x u y : Copy n) (left : rank g x≤rank g u) (right : rank g u≤rank g y) :
    score g u≤max (score g x) (score g y) := by
  cases xp : x.phase <;> cases up : u.phase <;> cases yp : y.phase <;>
    simp only [rank,xp,up,yp,Prod.Lex.toLex_le_toLex,lt_self_iff_false,zero_lt_one,
      Nat.not_lt_zero,one_ne_zero,zero_ne_one,false_or,true_and,false_and,or_false,neg_le_neg_iff] at left right
  all_goals first | exact left.trans (le_max_left ..) | exact right.trans (le_max_right ..)

theorem bounded (x : Copy n) : g.radius x.site≤score g x*g.factor^2 ∧ score g x≤g.radius x.site*g.factor := by
  by_cases zero : g.radius x.site=0
  · simp [score,zero]
  · obtain ⟨l,r⟩ := NativeWideOrder.memory_bounds g x (lt_of_le_of_ne (g.nonnegative _) (Ne.symm zero))
    exact ⟨l.le,r⟩

theorem radius (x u y : Copy n) (left : rank g x≤rank g u) (right : rank g u≤rank g y) :
    g.radius u.site≤g.factor^3*max (g.radius x.site) (g.radius y.site) := by
  have factor := zero_le_one.trans g.one
  have upper := (middle g x u y left right).trans (max_le_max (bounded g x).2 (bounded g y).2)
  rw [←max_mul_of_nonneg _ _ factor] at upper
  exact (bounded g u).1.trans ((mul_le_mul_of_nonneg_right upper (sq_nonneg _)).trans_eq (by ring))

end UndirectedSSSP.NativeSubatomShellSpan
