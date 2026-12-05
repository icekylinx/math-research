import NativeClockGaps

/-! Regroup normalized purchases by their primitive gap in a source
block. The weight of a cell is the sum of the inverse physical widths
at its actual visits. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedWeightedSlots
variable {Parent : Type*} [Fintype Parent] [DecidableEq Parent] (arity : Parent→Nat)
abbrev Slot := (j : Parent) × Fin (arity j)
variable (fee : Slot arity→ℝ)

def load (xs : List (Slot arity × ℝ)) (s : Slot arity) :=
  ((xs.filter (fun x => decide (x.1=s))).map Prod.snd).sum

def peak (xs : List (Slot arity × ℝ)) (j : Parent) :=
  ((List.finRange (arity j)).map (fun k => load arity xs ⟨j,k⟩)).foldr max 0

omit [Fintype Parent] in
theorem below (xs : List (Slot arity × ℝ)) (j : Parent) (k : Fin (arity j)) :
    load arity xs ⟨j,k⟩≤peak arity xs j := by
  have found : load arity xs ⟨j,k⟩∈(List.finRange (arity j)).map (fun k => load arity xs ⟨j,k⟩) :=
    List.mem_map_of_mem (f:=fun k => load arity xs ⟨j,k⟩) (List.mem_finRange _)
  unfold peak
  generalize (List.finRange (arity j)).map (fun k => load arity xs ⟨j,k⟩)=us at *
  induction us with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp found with eq|rest
    · exact eq ▸ le_max_left ..
    · exact (ih rest).trans (le_max_right ..)

omit [Fintype Parent] in
theorem positive (xs : List (Slot arity × ℝ)) (j : Parent) : 0≤peak arity xs j := by
  unfold peak
  generalize ((List.finRange (arity j)).map _)=us
  induction us with
  | nil => rfl
  | cons u us ih => exact ih.trans (le_max_right ..)

private theorem hit (s : Slot arity) (v : ℝ) :
    (∑j : Parent,∑k : Fin (arity j),if s=⟨j,k⟩ then v else 0)=v := by
  obtain ⟨i,t⟩ := s
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ different
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun eq => different (congrArg Sigma.fst eq).symm)
  · simp

theorem exact_cost (xs : List (Slot arity × ℝ)) : (xs.map (fun row => row.2*fee row.1)).sum=
    ∑j : Parent,∑k : Fin (arity j),load arity xs ⟨j,k⟩*fee ⟨j,k⟩ := by
  induction xs with
  | nil => simp [load]
  | cons u us ih =>
    have step (s : Slot arity) : load arity (u::us) s*fee s=
        (if u.1=s then u.2*fee u.1 else 0)+load arity us s*fee s := by
      by_cases eq : u.1=s
      · simp [load,eq,add_mul]
      · simp [load,eq]
    simp only [step,Finset.sum_add_distrib,hit arity,List.map_cons,List.sum_cons,ih]

theorem bounded (xs : List (Slot arity × ℝ)) (nonneg : ∀s,0≤fee s) (budget : Parent→ℝ)
    (local_bound : ∀j,(∑k : Fin (arity j),fee ⟨j,k⟩)≤budget j) :
    (xs.map (fun row => row.2*fee row.1)).sum≤∑j : Parent,peak arity xs j*budget j := by
  rw [exact_cost arity fee]
  apply Finset.sum_le_sum
  intro j _
  apply le_trans _ (mul_le_mul_of_nonneg_left (local_bound j) (positive arity xs j))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (below arity xs j k) (nonneg _))

end UndirectedSSSP.NativeAssignedWeightedSlots
