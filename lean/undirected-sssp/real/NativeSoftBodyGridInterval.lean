import NativeCappedNormalizedCursor

/-! Permanent child grids contain parent grid points on the closed
interval from their grid origin to their cap. The normalization and
spacing used here are those of adjacent physical clock scales. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGridInterval
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeAlignment (OnGrid)
open NativeClockMachine (Parent Frame)
open NativeCappedNormalizedCursor (first)

def Rule (tag : Option ℝ) (w span : ℝ) := ∀v,tag=some v→
  (w=v ∨ 2*w≤v) ∧ ((∃j : Nat,v=(j:ℝ)*w) ∨ 2*span<v)

private theorem seek {w : ℝ} (pos : 0<w) (z b : ℝ) (near : z<b+w) :
    let result := NativeWarmFrames.seek w pos z b
    result.1≤z ∧ z<result.1+w ∧ b=result.1+(result.2:ℝ)*w := by
  rw [NativeWarmFrames.seek.eq_def]
  split
  · rename_i stop
    exact ⟨stop,near,by simp⟩
  · have h := seek pos z (b-w) (by linarith [lt_of_not_ge (by assumption : ¬ b≤z)])
    dsimp only at h ⊢
    exact ⟨h.1,h.2.1,by push_cast;linarith [h.2.2]⟩
termination_by ArchiveRoot.budget (-b) (-z) w pos
decreasing_by
  rw [show -(b-w)=-b+w by ring]
  apply ArchiveRoot.advances
  linarith [lt_of_not_ge (by assumption : ¬ b≤z)]

theorem child (f : Frame v) (w : ℝ) (pos : 0<w) (z span top : ℝ) (on : OnGrid top v f.nominal)
    (seen : f.slice.Contains z) (normal : Rule (some v) w span) :
    let m := first w pos z span (.localCell f)
    top≤m.origin ∧ m.cap≤f.cap ∧ ∀x,OnGrid top v x→m.origin≤x→x≤m.cap→OnGrid m.origin w x := by
  let m := first w pos z span (.localCell f)
  obtain ⟨spacing,law⟩ := normal v rfl
  obtain ⟨lo,hi,_⟩ := (NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp seen
  change z<f.nominal+v at hi
  have starts : f.nominal≤m.origin := by
    change f.nominal≤((if z+span<f.nominal+v then (z,1) else
      let p := NativeWarmFrames.seek w pos z (f.nominal+v); (p.1,p.2+2)) : ℝ×Nat).1
    split
    · exact lo
    · rename_i hit
      let walked := NativeWarmFrames.seek w pos z (f.nominal+v)
      have spec := seek pos z (f.nominal+v) (by linarith)
      change walked.1≤z ∧ z<walked.1+w ∧ f.nominal+v=walked.1+(walked.2:ℝ)*w at spec
      change f.nominal≤walked.1
      have integral (j : Nat) (eq : v=(j:ℝ)*w) : f.nominal≤walked.1 := by
        have count : walked.2≤j := by
          by_contra! beyond
          have sep : ((j+1:Nat):ℝ)≤(walked.2:ℝ) := by exact_mod_cast beyond
          push_cast at sep
          nlinarith [mul_le_mul_of_nonneg_right sep pos.le,spec.2.1,spec.2.2]
        have le : (walked.2:ℝ)≤(j:ℝ) := by exact_mod_cast count
        linarith [mul_le_mul_of_nonneg_right le pos.le,spec.2.2]
      rcases law with ⟨j,eq⟩|short
      · exact integral j eq
      · rcases spacing with eq|small
        · exact integral 1 (by simpa using eq.symm)
        · linarith [spec.2.1,le_of_not_gt hit]
  have origin_ : top≤f.nominal := by
    obtain ⟨i,eq⟩ := on
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) f.positive.le)
  refine ⟨origin_.trans starts,min_le_right ..,?_⟩
  intro x grid lower upper
  by_cases past : z<x
  · exact NativeCappedClockRegular.child f top w on pos z span seen law x grid past upper
  · have regrid := NativeCappedClockRegular.subtract_grid f.positive on grid (starts.trans lower)
    obtain ⟨j,eq⟩ := regrid
    have zero : j=0 := by
      by_contra nonzero
      have one : (1:ℝ)≤(j:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr nonzero)
      linarith [mul_le_mul_of_nonneg_right one f.positive.le,le_of_not_gt past]
    rw [zero,Nat.cast_zero,zero_mul,add_zero] at eq
    exact ⟨0,by rw [Nat.cast_zero,zero_mul,add_zero];exact le_antisymm (eq ▸ starts) lower⟩

end UndirectedSSSP.NativeSoftBodyGridInterval
