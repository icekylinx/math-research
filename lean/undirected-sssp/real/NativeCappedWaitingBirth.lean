import NativeCappedWaitingPotential

/-! At an actual pivot the left and right residuals inherit their
respective physical adjacent prices. Both costs fit the allowance of
the single opened ordinal, including missing end neighbors. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedWaitingBirth

open scoped NNReal BigOperators
open NativeColdIntervals (Range)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeGapRelease (Children Send fee allowance bank mark)
open NativeCappedWaitingPotential (unit)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (c : Children G pts m)

def left (w : ℝ) (i : Fin (m+1)) := ((NativeGapRelease.before c i).map (fee c w)).getD 0
def right (w : ℝ) (i : Fin (m+1)) := ((NativeGapRelease.after c i).map (fee c w)).getD 0

theorem nonneg {w : ℝ} (pos : 0≤w) (i : Fin (m+1)) (q : Send c i) : 0≤fee c w q := by
  have h : 0≤q.gap.cost := add_nonneg q.gap.horizontal.coe_nonneg q.gap.vertical.coe_nonneg
  unfold fee;linarith [c.nonnegative i]

theorem left_nonneg {w : ℝ} (pos : 0≤w) (i : Fin (m+1)) : 0≤left c w i := by
  unfold left;cases NativeGapRelease.before c i with
  | none => exact le_rfl
  | some q => exact nonneg c pos i q

theorem right_nonneg {w : ℝ} (pos : 0≤w) (i : Fin (m+1)) : 0≤right c w i := by
  unfold right;cases NativeGapRelease.after c i with
  | none => exact le_rfl
  | some q => exact nonneg c pos i q

theorem cash (w : ℝ) (tags : Vector Bool (m+1)) (i : Fin (m+1)) (fresh : tags.get i=false) :
    left c w i+right c w i+bank c w (mark tags i)=bank c w tags := by
  have yes : (mark tags i).get i=true := Vector.getElem_set_self i.isLt
  have prior := Finset.sum_erase_add (Finset.univ : Finset (Fin (m+1)))
    (fun x => if tags.get x then (0:ℝ) else allowance c w x) (Finset.mem_univ i)
  have newer := Finset.sum_erase_add (Finset.univ : Finset (Fin (m+1)))
    (fun x => if (mark tags i).get x then (0:ℝ) else allowance c w x) (Finset.mem_univ i)
  have same : (∑x∈Finset.univ.erase i,if (mark tags i).get x then (0:ℝ) else allowance c w x)=
      ∑x∈Finset.univ.erase i,if tags.get x then 0 else allowance c w x := by
    apply Finset.sum_congr rfl
    intro x mem
    rw [NativeCappedMarks.get,ite_eq_right (Finset.ne_of_mem_erase mem)]
  unfold bank
  rw [←prior,←newer,yes,fresh]
  simp only [↓reduceIte,Bool.false_eq_true,add_zero,same]
  unfold left right allowance
  ring

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m) (f : Frame w)
variable (r : Range h) (tags : Vector Bool (m+1)) (s : State A T full h) {p : Pivot A h m}
variable (picked : (NativeColdForce.step slots leaders c d f r tags s).pivot=some p)
variable (started : ∀i,s.store.machine.reached (c.anchor.get i)≤f.nominal+w)

include picked started in
theorem arrived (q : Send c p.index) (sent : q∈NativeGapRelease.issued c tags p.index) :
    max 0 ((NativeColdForce.step slots leaders c d f r tags s).physical.store.machine.key (c.anchor.get q.target)+w-f.nominal)≤fee c w q := by
  have raw := NativeCappedWaitingBoundary.installed slots leaders c d f r tags s p picked q sent (started _)
  have here := NativeCappedMarks.admitted slots c d f leaders r tags s picked
  have hit := ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi p.key).mp here).2.1
  change p.key<f.nominal+w at hit
  have gap : 0≤q.gap.cost := add_nonneg q.gap.horizontal.coe_nonneg q.gap.vertical.coe_nonneg
  have time : NativeCappedWaitingBoundary.Limit c f p q≤f.nominal+w+c.reserve.get p.index+q.gap.cost := by
    apply max_le <;> linarith [c.nonnegative p.index]
  exact max_le (nonneg c f.positive.le p.index q) (by unfold fee;linarith)

include picked started in
theorem preceding (i u : Fin (m+1)) (adj : u.val+1=p.index.val) (cold : tags.get u=false) :
    unit c (NativeColdForce.step slots leaders c d f r tags s).physical.store.machine.key w f.nominal i u≤left c w p.index := by
  have flags := (NativeCappedMarks.actual slots c d f leaders r tags s).2
  simp only [NativeCappedMarks.Flags,picked] at flags
  have exists_ (k : Fin (m+1)) (adj : u.val+1=k.val) : ∃q : Send c k,NativeGapRelease.before c k=some q ∧ q.target=u := by
    induction k using Fin.cases with
    | zero => simp at adj
    | succ v =>
      have who : u=v.castSucc := Fin.ext (by change u.val+1=v.val+1 at adj;change u.val=v.val;omega)
      exact ⟨⟨v.castSucc,(c.between v).back⟩,rfl,who.symm⟩
  obtain ⟨q,before,who⟩ := exists_ _ adj
  have sent : q∈NativeGapRelease.issued c tags p.index := by
    simp [NativeGapRelease.issued,flags.1,NativeGapRelease.available,before,who,cold]
  have bound := arrived c slots leaders d f r tags s picked started q sent
  rw [who] at bound
  rw [left,before];exact (max_le_max le_rfl (sub_le_sub_right (add_le_add (min_le_right ..) (le_refl w)) _)).trans bound

include picked started in
theorem following (u j : Fin (m+1)) (adj : p.index.val+1=u.val) (cold : tags.get u=false) :
    unit c (NativeColdForce.step slots leaders c d f r tags s).physical.store.machine.key w f.nominal u j≤right c w p.index := by
  have flags := (NativeCappedMarks.actual slots c d f leaders r tags s).2
  simp only [NativeCappedMarks.Flags,picked] at flags
  have exists_ (k : Fin (m+1)) (adj : k.val+1=u.val) : ∃q : Send c k,NativeGapRelease.after c k=some q ∧ q.target=u := by
    induction k using Fin.lastCases with
    | last => have high := u.isLt;change m+1=u.val at adj;omega
    | cast v =>
      have who : u=v.succ := Fin.ext adj.symm
      exact ⟨⟨v.succ,c.between v⟩,by simp [NativeGapRelease.after],who.symm⟩
  obtain ⟨q,after_,who⟩ := exists_ _ adj
  have sent : q∈NativeGapRelease.issued c tags p.index := by
    simp [NativeGapRelease.issued,flags.1,NativeGapRelease.available,after_,who,cold]
  have bound := arrived c slots leaders d f r tags s picked started q sent
  rw [who] at bound
  rw [right,after_];exact (max_le_max le_rfl (sub_le_sub_right (add_le_add (min_le_left ..) (le_refl w)) _)).trans bound

end UndirectedSSSP.NativeCappedWaitingBirth
