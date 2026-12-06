import NativeSchedule

/-! Native grid alignment at a positively opened child and its additive
cost. Only successive additions/subtractions and comparisons are needed to
construct the opening cell. -/
noncomputable section
namespace UndirectedSSSP.NativeAlignment

def rewind (width z : ℝ) : Nat → ℝ → ℝ × Nat
  | 0, b => (b,0)
  | fuel+1, b =>
    if z<b then
      let old := rewind width z fuel (b-width)
      (old.1,old.2+1)
    else (b,0)

theorem rewind_spec (width z : ℝ) (_positive : 0<width) (fuel : Nat) (b : ℝ)
    (budget : b-(fuel:ℝ)*width ≤ z) (near : z<b+width) :
    let result := rewind width z fuel b
    result.1 ≤ z ∧ z < result.1+width ∧ b=result.1+(result.2:ℝ)*width ∧
      result.2≤fuel ∧ (result.2:ℝ)*width < b-z+width := by
  induction fuel generalizing b with
  | zero => simp [rewind] at *; exact ⟨budget,near,by linarith⟩
  | succ n ih =>
    by_cases back : z<b
    · let old := rewind width z n (b-width)
      have cap : b-width-(n:ℝ)*width≤z := by push_cast at budget; linarith
      have fits : z < b-width+width := by linarith
      obtain ⟨first,last,index,count,cost⟩ := ih (b-width) cap fits
      change old.1≤z at first
      change z<old.1+width at last
      change b-width=old.1+(old.2:ℝ)*width at index
      change old.2≤n at count
      simp only [rewind,if_pos back,Nat.cast_add,Nat.cast_one]
      change old.1≤z ∧ z<old.1+width ∧ b=old.1+((old.2:ℝ)+1)*width ∧
        old.2+1≤n+1 ∧ ((old.2:ℝ)+1)*width<b-z+width
      exact ⟨first,last,by linarith,Nat.succ_le_succ count,by linarith⟩
    · simp [rewind,back,le_of_not_gt back,near]
      linarith

def origin (first span boundary width : ℝ) (fuel : Nat) : ℝ :=
  if first+span<boundary then first else (rewind width first fuel boundary).1

def OnGrid (a h t : ℝ) := ∃ j : Nat, t=a+(j:ℝ)*h

/-- Connected normalization tables have an integer parent/child ratio.
Disconnected tables guarantee less than half a parent step of child
lifetime. Either case places every intervening parent nominal boundary
on the child's actual constructed lattice. -/
theorem parent_boundary (z span b w parent : ℝ) (fuel : Nat)
    (starts : z<b) (positive : 0<w) (parentPositive : 0<parent)
    (capacity : b-(fuel:ℝ)*w≤z) (normalized : (∃ m : Nat, parent=(m:ℝ)*w) ∨ 2*span<parent)
    (j : Nat) (visible : b+(j:ℝ)*parent≤z+span) :
    OnGrid (origin z span b w fuel) w (b+(j:ℝ)*parent) := by
  have shift : 0 ≤ (j:ℝ)*parent := mul_nonneg (Nat.cast_nonneg _) parentPositive.le
  have inRange : ¬ z+span<b := by linarith
  rw [origin,if_neg inRange]
  have result := rewind_spec w z positive fuel b capacity (by linarith)
  let k := (rewind w z fuel b).2
  have base : b=(rewind w z fuel b).1+(k:ℝ)*w := result.2.2.1
  rcases normalized with ⟨m,mult⟩ | short
  · refine ⟨k+j*m,?_⟩
    calc
      b+(j:ℝ)*parent = ((rewind w z fuel b).1+(k:ℝ)*w)+(j:ℝ)*parent :=
        congrArg (fun v => v+(j:ℝ)*parent) base
      _ = _ := by rw [mult]; push_cast; ring
  · have zero : j=0 := by
      by_contra nonzero
      have oneNat : 1≤j := by omega
      have one : (1:ℝ)≤ j := by exact_mod_cast oneNat
      have jumps := mul_le_mul_of_nonneg_right one parentPositive.le
      linarith
    exact ⟨k,by simpa [zero] using base⟩

/-- Every successful backward step pays one unit-width of opening slack.
The number of comparisons, including the final check, has one more unit. -/
theorem opening_cost (z span b w : ℝ) (fuel : Nat) (positive : 0<w) (near : z≤b)
    (used : b≤z+span) (capacity : b-(fuel:ℝ)*w≤z) :
    ((rewind w z fuel b).2:ℝ)*w < span+w := by
  have result := rewind_spec w z positive fuel b capacity (by linarith)
  linarith [result.2.2.2.2]

/-- Count actual nominal intervals examined until the cap. The extra
interval when the cap is a boundary is its required closed singleton. -/
def visits (width cap : ℝ) : Nat → ℝ → Nat
  | 0, _ => 1
  | fuel+1, lo => if cap<lo+width then 1 else 1+visits width cap fuel (lo+width)

theorem visits_cost (w cap lo : ℝ) (_positive : 0<w) (inside : lo≤cap) (fuel : Nat) :
    ((visits w cap fuel lo:Nat):ℝ)*w ≤ cap-lo+w := by
  induction fuel generalizing lo with
  | zero => simp [visits]; linarith
  | succ n ih =>
    by_cases stop : cap<lo+w
    · simp [visits,stop]; linarith
    · have move := ih (lo+w) (le_of_not_gt stop)
      simp only [visits,if_neg stop,Nat.cast_add,Nat.cast_one]
      linarith

/-- An untouched residual range receives a finite neighboring boundary
offer at max(next boundary, opening price + child span + original gap).
Before that price or a prior permanent cap, it can be inspected only the
stated number of times, irrespective of the real-weight exponents. -/
theorem residual_cost (w lo z child gap : ℝ) (positive : 0<w) (_inCell : lo≤z)
    (beforeEnd : z<lo+w) (span : 0≤child) (gapNonnegative : 0≤gap) (fuel : Nat) :
    ((visits w (max (lo+w) (z+child+gap)) fuel lo:Nat):ℝ)*w ≤ 2*w+child+gap := by
  have cap : lo ≤ max (lo+w) (z+child+gap) := by linarith [le_max_left (lo+w) (z+child+gap)]
  have count := visits_cost w _ lo positive cap fuel
  rcases le_total (lo+w) (z+child+gap) with less | more
  · rw [max_eq_right less] at count ⊢
    linarith
  · rw [max_eq_left more] at count ⊢
    linarith

end UndirectedSSSP.NativeAlignment
