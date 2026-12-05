import NativeActivePropagation
import NativeOrdinaryIngressFrontier
import NativeCappedKeyDrops

/-! The emitted scalar in a numbered clipped writer remains in the actual offer archive of the resident. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryLiteralReceipts
open scoped NNReal
open NativeColdPhysical (State physical)
open NativeActivePropagation (LiteralOffers)
variable {V Id : Type} {G : OriginalOutput.Graph V ℝ≥0 Id} {k h : Nat} {point : Fin k→V} {t : MarkTree.Tree ℝ}
variable (rows : PhysicalBusiness.GraphRows G point) (loc : NativePhysicalCalendar.Addressing (Fin k) (Fin k) t)
variable (slot : NativeColdOffers.Handles (Fin k) h)
local notation "S" => State (Fin k) (Fin k) t h
local notation "ok" => LiteralOffers rows loc

theorem shrink {s u : S} (drop : NativeCappedKeyDrops.Drops s u) (old : ok (physical s)) : ok (physical u) := by
  intro e member b installed v read row sent target price issued
  change e∈u.samples at member
  rw [drop.samples] at member
  change _∈u.store.machine.body.offers
  rw [drop.book]
  exact old e member b installed v read row sent target price issued

theorem seeded (s : S) (zs : List (NativeOrdinaryService.Seed k)) (old : ok (physical s)) :
    ok (physical (zs.foldl (NativeOrdinaryService.offer slot) s)) := by
  induction zs generalizing s with
  | nil => exact old
  | cons z zs ih =>
    apply ih (NativeOrdinaryService.offer slot s z)
    intro e member b installed v read row sent target price issued
    change _∈(NativeOrdinaryService.offer slot s z).store.machine.body.offers
    simp only [NativeOrdinaryService.offer,NativeColdOffers.machine,WindowExhaustion.update]
    exact old e member b installed v read row sent target price issued

theorem leaf (x : MarkTree.Site t) (p : NativeClockMachine.Parent tag) (cuts : MarkTree.Site t→NativeCuts.Cut ℝ)
    (s : S) (old : ok (physical s)) :
    ok (physical (NativeColdObservation.visit slot loc rows x p cuts s).1) := by
  unfold NativeColdObservation.visit
  cases who : loc.handle x with
  | none => exact old
  | some a =>
    dsimp only
    cases used : s.store.machine.finished a with
    | true => exact old
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases hit : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let fire := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        change ok (physical (NativeColdPhysical.callback slot loc rows x a cuts fire s))
        rw [NativeCappedKeyDrops.callback]
        exact NativeActivePropagation.commit rows loc x a cuts fire (physical s) old

end UndirectedSSSP.NativeOrdinaryLiteralReceipts
