import NativeCappedSplits

/-! Typed lower bounds for actual retired callbacks, including callbacks
observed at the permanent cap. An unexpired register is never observed
later than its current key. Every physical offer and recorded original
edge remains in the same business book as the observed event. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedEvents

open scoped NNReal
open NativeClockMachine (Parent)
open NativeColdObservation (limit selected visit)
open NativeColdOffers (Handles Synced)
open NativeColdPhysical (State physical)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph IsDistance)
open PhysicalBusiness (GraphRows)
open RoleBaselines (Model)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

theorem last (p : Parent k) {z : ℝ} (hit : limit p=some z) : z=p.cap := by
  cases p <;> simpa [limit,Parent.cap] using (by
    simp [limit] at hit;exact hit.2.symm : z=_)

theorem lower (p : Parent k) (stored z value : ℝ) (picked : selected p stored=some z)
    (key : value≤stored) (cap : value≤p.cap) : value≤z := by
  unfold selected at picked
  split at picked
  · exact Option.some.inj picked ▸ key
  · exact (last p picked).symm ▸ cap

theorem timely (p : Parent k) (stored z : ℝ) (pending : p.lo≤stored) (picked : selected p stored=some z) : z≤stored := by
  unfold selected at picked
  split at picked
  · exact le_of_eq (Option.some.inj picked).symm
  · rename_i missed
    have allowed := NativeColdObservation.admitted p picked
    by_contra! later
    have earlier := later.trans_le (NativeSchedule.accepted_le allowed.2)
    exact missed ⟨pending,by
      cases closed : p.hi.closed with
      | false => simpa [NativeCuts.Cut.Admits,closed] using (not_le.mpr earlier)
      | true => simpa [NativeCuts.Cut.Admits,closed] using earlier.le⟩

variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V}
variable (slots : Handles A h) (loc : Addressing A T g) (rows : GraphRows G point) (src : V) (prices : Model V)

theorem priced (metric : ∀v,IsDistance G src v (prices.distance v)) (typed : ∀ b∈rows.batches,∀row∈b.rows,prices.Typed row)
    (registered : NativePrices.Registered loc.ports rows) (x : Site g) (p : Parent k) (cuts : Site g → Cut ℝ)
    (s : State A T g h) {mask} (sync : Synced slots s.store) (ok : NativeSplitInvariant.Correct 3 h s.store.bank mask)
    (prior : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical s))
    (cap : ∀a,loc.handle x=some a → prices.baseline (loc.ports.template a).address≤p.cap) :
    NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical (visit slots loc rows x p cuts s).1) := by
  unfold visit
  cases name : loc.handle x with
  | none => exact prior
  | some a =>
    dsimp only
    cases used : s.store.machine.finished a with
    | true => exact prior
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases found : selected p (s.store.machine.key a) with
      | none => exact prior
      | some z =>
        let fire := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        have actual := NativeColdPhysical.executed slots loc rows x a cuts fire s sync ok
        change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc
          (physical (NativeColdPhysical.callback slots loc rows x a cuts fire s))
        rw [actual.1]
        exact NativeRolePrices.act_lower prices loc rows metric typed registered x a cuts fire (physical s)
          (lower p _ z _ found (prior.2 a) (cap a name)) prior

end UndirectedSSSP.NativeCappedEvents
