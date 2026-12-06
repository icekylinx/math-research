import NativeLocalBase

/-! Choose the least power of two covering a local distortion by real
comparisons and additions from one. The termination measure is erased.
The recorded counter includes the final successful comparison. -/
noncomputable section
namespace UndirectedSSSP.NativeDistortionScale
open scoped NNReal
structure Scale where
  rank : Nat
  price : ℝ≥0
  additions : Nat
  tests : Nat

private theorem finite (C : ℝ≥0) : ∃j : Nat,C≤(2:ℝ≥0)^j := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ≥0)<2)
  exact ⟨j,h.le⟩

private def remaining (C : ℝ≥0) (j : Nat) := Nat.find (finite C)-j

private theorem decrease {C w : ℝ≥0} {j : Nat} (exact : w=(2:ℝ≥0)^j) (low : ¬C≤w) : remaining C (j+1)<remaining C j := by
  have later : j<Nat.find (finite C) := by
    by_contra! before
    exact low ((Nat.find_spec (finite C)).trans ((pow_le_pow_right₀ (by norm_num) before).trans_eq exact.symm))
  unfold remaining; omega

private theorem doubled {w : ℝ≥0} {j : Nat} (h : w=(2:ℝ≥0)^j) : w+w=(2:ℝ≥0)^(j+1) := by rw [h,pow_succ]; ring

def seek (C w : ℝ≥0) (j : Nat) (exact : w=(2:ℝ≥0)^j) : Scale :=
  if _done : C≤w then ⟨j,w,0,1⟩ else
    let rest := seek C (w+w) (j+1) (doubled exact)
    {rest with additions := rest.additions+1,tests := rest.tests+1}
termination_by remaining C j
decreasing_by exact decrease exact _done

def cover (C : ℝ≥0) := seek C 1 0 (by simp)

private theorem at_seek (C w : ℝ≥0) (j : Nat) (exact : w=(2:ℝ≥0)^j) :
    let s := seek C w j exact
    C≤s.price ∧ s.price=2^s.rank ∧ j+s.additions=s.rank ∧ s.tests=s.additions+1 ∧
      ∀k,j≤k → C≤(2:ℝ≥0)^k → s.rank≤k := by
  rw [seek]
  split <;> rename_i test
  · exact ⟨test,exact,rfl,rfl,fun _ ge _ => ge⟩
  · have ⟨covered,price,depth,count,least⟩ := at_seek C (w+w) (j+1) (doubled exact)
    refine ⟨covered,price,by dsimp only; omega,by dsimp only; omega,?_⟩
    intro k bound ok
    apply least _ _ ok
    by_contra! shorter
    have eq : k=j := by omega
    rw [eq,←exact] at ok
    exact test ok
termination_by remaining C j
decreasing_by apply decrease exact; assumption

theorem spec (C : ℝ≥0) : C≤(cover C).price ∧ (cover C).price=2^(cover C).rank ∧
    (cover C).additions=(cover C).rank ∧ (cover C).tests=(cover C).rank+1 ∧
    ∀j,C≤(2:ℝ≥0)^j → (cover C).rank≤j := by
  obtain ⟨a,b,c,d,e⟩ := at_seek C 1 0 (by simp)
  change _≤(cover C).price at a
  change (cover C).price=_ at b
  change 0+(cover C).additions=(cover C).rank at c
  change (cover C).tests=(cover C).additions+1 at d
  rw [Nat.zero_add] at c
  exact ⟨a,b,c,d.trans (congrArg (·+1) c),fun j h => e j (Nat.zero_le _) h⟩

end UndirectedSSSP.NativeDistortionScale
