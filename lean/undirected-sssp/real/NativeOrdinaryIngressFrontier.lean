import NativeOrdinaryService
import NativeCappedTimelyReceipt
import NativeCappedFrontierFloor

/-! Inbox writes modify physical direct data and pending keys, while the timestamped scalar and split records persist. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryIngressFrontier
open scoped NNReal
open NativeOrdinaryService (Seed offer)
open NativeColdPhysical (State physical)
open NativeCappedFrontierFloor (Above)
open NativeCappedTimelyReceipt (History)
variable {k h : Nat} {t : MarkTree.Tree ℝ} (slot : NativeColdOffers.Handles (Fin k) h)
variable (loc : NativePhysicalCalendar.Addressing (Fin k) (Fin k) t) (opening bound : ℝ)
local notation "State_" => State (Fin k) (Fin k) t h

theorem offer_history (s : State_) (z : Seed k) (old : History loc opening (physical s)) :
    History loc opening (physical (offer slot s z)) := by
  let book := s.store.machine.body
  let fresh := {book with physical:=PhysicalBusiness.put book.physical z.target .direct z.price}
  let warm := {s with store:={s.store with machine:={s.store.machine with body:=fresh}}}
  have prior : History loc opening (physical warm) :=
    ⟨⟨old.pending.1,old.pending.2⟩,old.serial,old.received_bound⟩
  apply NativeCappedTimelyReceipt.shrink loc opening (s:=warm) _ prior
  constructor
  · simp [offer,NativeColdOffers.machine,WindowExhaustion.update,warm,fresh,book]
  · rfl
  · simp [offer,NativeColdOffers.machine,WindowExhaustion.update,warm,fresh,book]
  · intro a
    by_cases eq : a=z.target
    · subst a
      simpa [offer,NativeColdOffers.machine,WindowExhaustion.update,warm] using
        (min_le_left (s.store.machine.key z.target) (max (s.store.machine.reached z.target) (max z.floor (z.price:ℝ))))
    · simp [offer,NativeColdOffers.machine,WindowExhaustion.update,warm,eq]

theorem offer_above (s : State_) (z : Seed k) (paid : bound≤z.floor)
    (old : ∀a,Above a bound s) : ∀a,Above a bound (offer slot s z) := by
  intro a unfinished
  have flag : s.store.machine.finished a=false := by
    simpa [offer,NativeColdOffers.machine,WindowExhaustion.update] using unfinished
  by_cases eq : a=z.target
  · subst a
    simp only [offer,NativeColdOffers.machine,WindowExhaustion.update,ite_true]
    exact le_min (old _ flag) (paid.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · simpa [offer,NativeColdOffers.machine,WindowExhaustion.update,eq] using old a flag

theorem batch (s : State_) (zs : List (Seed k)) (paid : ∀z∈zs,bound≤z.floor)
    (hist : History loc opening (physical s)) (old : ∀a,Above a bound s) :
    let out := zs.foldl (offer slot) s
    History loc opening (physical out) ∧ ∀a,Above a bound out := by
  induction zs generalizing s with
  | nil => exact ⟨hist,old⟩
  | cons z zs ih =>
    exact ih _ (fun e he => paid e (List.mem_cons_of_mem _ he)) (offer_history slot loc opening s z hist)
      (offer_above slot bound s z (paid z List.mem_cons_self) old)

end UndirectedSSSP.NativeOrdinaryIngressFrontier
