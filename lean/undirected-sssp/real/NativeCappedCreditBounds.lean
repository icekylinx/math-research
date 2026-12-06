import NativeCappedRecursiveCredit

/-! All dormant and live subtree balances are nonnegative. Dropping
the final cache therefore releases its leftover reserves. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedCreditBounds
open scoped NNReal
open NativeColdProgram (Program Saved)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdOrder (Item)
open NativeCappedShape (Shape)
open NativeClockGaps (Anchors)
open NativeCappedRecursiveCredit (budget balance active dormant)
open NativeCappedWaitingCash (income)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))

theorem fixed (c : NativeGapRelease.Children G pts m) (w r : ℝ) (pos : 0≤w) (nn : 0≤r) : 0≤income c w r := by
  have radii : ∀i,0≤c.reserve.get i := c.nonnegative
  have paths : ∀i,0≤(c.between i).cost := fun i => add_nonneg (c.between i).horizontal.coe_nonneg (c.between i).vertical.coe_nonneg
  unfold income
  exact add_nonneg (add_nonneg (add_nonneg nn (by positivity)) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => add_nonneg (radii i) (by positivity)))) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => paths i))

theorem unopened (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name) :
    0≤budget k p := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih => cases p with
    | inl => exact le_rfl
    | inr g =>
      exact add_nonneg (div_nonneg (fixed g.gaps g.width g.reserve g.positive.le shape.1.nonnegative) g.positive.le)
        (Finset.sum_nonneg fun i _ => ih (g.child i) _ (shape.2 i))

theorem unused (b : Fin (m+1) → ℝ) (nn : ∀i,0≤b i) (tags : Vector Bool (m+1)) : 0≤dormant b tags := by
  apply Finset.sum_nonneg
  intro i _
  split <;> first | exact le_rfl | exact nn i

theorem saved (v : M → ℝ) (nn : ∀x,0≤v x) (items : List (Item M h m)) : 0≤active v items := by
  apply List.sum_nonneg
  intro y present
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp present
  cases x <;> first | exact le_rfl | apply nn

theorem live (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (mem : Saved k p) (s : State A T full h) : 0≤balance slots leaders k p name shape mem s := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih => cases p with
    | inl => exact le_rfl
    | inr g =>
      simp only [balance]
      apply add_nonneg
      swap
      · apply saved
        intro b
        exact ih _ _ (shape.2 b.1) b.2
      apply add_nonneg _ (unused _ (fun i => unopened slots leaders k _ _ (shape.2 i)) _)
      apply div_nonneg _ g.positive.le
      cases cache : mem.cursor with
      | none => exact fixed g.gaps g.width g.reserve g.positive.le shape.1.nonnegative
      | some last =>
        change 0≤NativeCappedWaitingCursor.left shape.1.bands g.gaps g.width (some last) _
        cases nxt : last.next with
        | none => simp [NativeCappedWaitingCursor.left,nxt]
        | some at_ => simpa only [NativeCappedWaitingCursor.left,nxt] using NativeCappedWaitingCash.nonnegative shape.1.bands g.gaps g.width g.positive last.cap at_ (⟨s,mem.opened,mem.items⟩ : NativeColdProgram.Loop _ _ _ _ _ _)

end UndirectedSSSP.NativeCappedCreditBounds
