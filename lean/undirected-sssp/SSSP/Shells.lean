import Std

/-! From the three-point no-peak inequality to two adjacent memory states.
Indices refer to an actual finite sequence of occupied shell levels. -/
namespace UndirectedSSSP.Shells

/-- Stable minimizing index in the prefix ending at n. -/
def firstMin (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => let a := firstMin f n
             if f a ≤ f (n+1) then a else n+1

theorem firstMin_spec (f : Nat → Nat) (n : Nat) :
    firstMin f n ≤ n ∧ ∀ i ≤ n, f (firstMin f n) ≤ f i := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    simp only [firstMin]
    split <;> rename_i h
    · refine ⟨by omega, ?_⟩
      intro i hi
      by_cases hp : i ≤ n
      · exact ih.2 i hp
      · have : i = n+1 := by omega
        simpa [this] using h
    · refine ⟨by omega, ?_⟩
      intro i hi
      by_cases hp : i ≤ n
      · have := ih.2 i hp
        omega
      · have : i = n+1 := by omega
        rw [this]
        exact Nat.le_refl _

def low (f : Nat → Nat) (i : Nat) := f (firstMin f i)

theorem inward_update (f : Nat → Nat) (i : Nat) :
    low f (i+1) = min (low f i) (f (i+1)) := by
  simp only [low, firstMin]
  split <;> rename_i h
  · exact (Nat.min_eq_left h).symm
  · exact (Nat.min_eq_right (by omega)).symm

/-- Outward memories start afresh at p. -/
def high (f : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => f p
  | j+1 => max (high f p j) (f (p+j+1))

theorem outward_update (f : Nat → Nat) (p j : Nat) :
    high f p (j+1) = max (high f p j) (f (p+j+1)) := rfl

theorem high_attained (f : Nat → Nat) (p j : Nat) :
    ∃ i, p ≤ i ∧ i ≤ p+j ∧ high f p j = f i := by
  induction j with
  | zero => exact ⟨p, by omega, by omega, rfl⟩
  | succ j ih =>
    rw [outward_update]
    by_cases h : high f p j ≤ f (p+j+1)
    · exact ⟨p+j+1, by omega, by omega, Nat.max_eq_right h⟩
    · obtain ⟨i, hlo, hhi, he⟩ := ih
      exact ⟨i, hlo, by omega, (Nat.max_eq_left (by omega)).trans he⟩

/-- Under the no-peak hypothesis the inward and outward transitions each use
only the native level and its designated adjacent level. No monotonicity of
the input sequence is assumed. A sequence of one vertex has length index 0. -/
theorem two_adjacent_levels (f : Nat → Nat) (last : Nat)
    (noPeak : ∀ i j k, i ≤ j → j ≤ k → k ≤ last → f j ≤ max (f i) (f k) + 1) :
    let p := firstMin f last
    p ≤ last ∧
    (∀ i ≤ p, low f i ≤ f i ∧ f i ≤ low f i + 1) ∧
    (∀ j, p+j ≤ last → f (p+j) ≤ high f p j ∧ high f p j ≤ f (p+j) + 1) := by
  let p := firstMin f last
  have hs := firstMin_spec f last
  have hp : p ≤ last := hs.1
  refine ⟨hp, ?_, ?_⟩
  · intro i hi
    have hlocal := firstMin_spec f i
    refine ⟨hlocal.2 i (Nat.le_refl i), ?_⟩
    have hr := noPeak (firstMin f i) i p hlocal.1 hi hp
    have hm : f p ≤ f (firstMin f i) := hs.2 _ (by omega)
    rw [Nat.max_eq_left hm] at hr
    exact hr
  · intro j hj
    refine ⟨?_, ?_⟩
    · cases j with
      | zero => exact Nat.le_refl _
      | succ j => exact Nat.le_max_right _ _
    · obtain ⟨i, hlo, hhi, he⟩ := high_attained f p j
      have hr := noPeak p i (p+j) hlo hhi hj
      have hm : f p ≤ f (p+j) := hs.2 _ hj
      rw [Nat.max_eq_right hm] at hr
      exact he ▸ hr

end UndirectedSSSP.Shells
