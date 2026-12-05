import NativeOrdinaryWatchedPrice

/-! An actual member of the mailbox batch establishes the watched key and direct quote at the original sample serial. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryInboxCapture
open scoped NNReal
open NativeOrdinaryService (Seed offer)
open NativeColdPhysical (State physical)
open NativeCappedTimelyReceipt (History)
open NativeOrdinaryWatchedPrice (Holds)
variable {k h : Nat} {t : MarkTree.Tree ℝ} (slot : NativeColdOffers.Handles (Fin k) h)
variable (loc : NativePhysicalCalendar.Addressing (Fin k) (Fin k) t)
local notation "S" => State (Fin k) (Fin k) t h

theorem next (s : S) (z : Seed k) : (offer slot s z).store.machine.body.next=s.store.machine.body.next := by
  simp [offer,NativeColdOffers.machine,WindowExhaustion.update]

theorem captured (lo : ℝ) (s : S) (zs : List (Seed k)) (z : Seed k) (member : z∈zs)
    (opened : lo≤(z.price:ℝ)) (arrived : z.floor≤(z.price:ℝ)) (hist : History loc lo (physical s)) :
    Holds z.target z.price s.store.machine.body.next (zs.foldl (offer slot) s) := by
  induction zs generalizing s with
  | nil => cases member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with same|known
    · subst z
      exact NativeOrdinaryWatchedPrice.seeded slot x.target x.price _ _ xs
        (NativeOrdinaryWatchedPrice.initial slot x.target x.price s x rfl rfl
          ((hist.pending.1 x.target).le.trans opened) arrived hist.serial)
    · have got := ih (offer slot s x) known (NativeOrdinaryIngressFrontier.offer_history slot loc lo s x hist)
      rw [next] at got
      exact got

theorem clear (s : S) (z : Seed k) (started : s.store.machine.reached z.target≤(z.price:ℝ))
    (arrived : z.floor≤(z.price:ℝ)) (unseen : ∀e∈s.samples,e.handle≠z.target) :
    Holds z.target z.price 0 (offer slot s z) := by
  refine ⟨?_,?_,?_⟩
  · simp only [offer,NativeColdOffers.machine,WindowExhaustion.update,ite_true]
    exact (min_le_right _ _).trans (max_le started (max_le arrived le_rfl))
  · simp only [offer,NativeColdOffers.machine,WindowExhaustion.update]
    exact ExteriorWrites.put_writes _ z.target .direct z.price
  · intro x listed found _
    exact False.elim (unseen x listed found)

theorem first (lo : ℝ) (s : S) (zs : List (Seed k)) (z : Seed k) (member : z∈zs)
    (opened : lo≤(z.price:ℝ)) (arrived : z.floor≤(z.price:ℝ)) (hist : History loc lo (physical s))
    (unseen : ∀e∈s.samples,e.handle≠z.target) : Holds z.target z.price 0 (zs.foldl (offer slot) s) := by
  induction zs generalizing s with
  | nil => cases member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with same|known
    · subst z
      exact NativeOrdinaryWatchedPrice.seeded slot x.target x.price 0 _ xs
        (clear slot s x ((hist.pending.1 x.target).le.trans opened) arrived unseen)
    · exact ih (offer slot s x) known (NativeOrdinaryIngressFrontier.offer_history slot loc lo s x hist) unseen

end UndirectedSSSP.NativeOrdinaryInboxCapture
