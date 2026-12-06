import NativeSoftBodyFrontierTransaction
import GlobalIncidences
import ReadyItems

/-! A ticket eligible before the closure retires in that closure. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyDueRetirement
open scoped NNReal
open RawRetirement (Bank Covers eligible minimum run)
open ClosedPhysicalRoot (Book Ports)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {T A : Type} [DecidableEq T]
variable (admit : T→ℝ≥0→Prop) [∀t z,Decidable (admit t z)]
variable (rows : T→List (T×ℝ≥0)) (sites : List T)

theorem cheaper (n : Nat) (bank : Bank T ℝ≥0) (t : T) (z : ℝ≥0) (known : Covers (bank.raw t) z) :
    Covers ((run admit rows sites n bank).raw t) z := by
  induction n generalizing bank with
  | zero => exact known
  | succ n ih =>
    unfold run;split
    · exact known
    · apply ih;exact RawRetirement.relax_preserves known _ _

omit [DecidableEq T] in
private theorem count (done_ : T→Option ℝ≥0) (xs : List T) : RawRetirement.liveCount done_ xs≤xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons t ts ih => cases h : done_ t <;> simp [RawRetirement.liveCount,h] <;> omega

theorem due (down : ∀t u v,u≤v → admit t v → admit t u) (bank : Bank T ℝ≥0) (t : T) (listed : t∈sites)
    (z : ℝ≥0) (raw : bank.raw t=some z) (admitted : admit t z) :
    ((run admit rows sites sites.length bank).done t).isSome=true := by
  let after := run admit rows sites sites.length bank
  have finished := RawRetirement.run_drains (admit:=admit) rows sites sites.length bank (count bank.done sites)
  have spec := RawRetirement.minimum_spec (eligible after admit) sites
  change minimum (eligible after admit) sites=none at finished
  rw [finished] at spec
  have empty := spec t listed
  obtain ⟨v,value,le⟩ := cheaper admit rows sites sites.length bank t z ⟨z,raw,le_rfl⟩
  cases old : after.done t with
  | some => rfl
  | none =>
    have hit : eligible after admit t=some v := RawRetirement.eligible_some.mpr ⟨old,value,down t v z le admitted⟩
    rw [empty] at hit;contradiction

variable {G : OriginalOutput.Graph V ℝ≥0 I} {point : T→V} (ports : Ports A T) (business : PhysicalBusiness.GraphRows G point)
variable (cuts : A→Cut ℝ) (a : A) (key : ℝ) (book : Book A T)

abbrev gate : T→ℝ≥0→Prop := RawRetirement.InCut (⟨[],ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports a key book.next)⟩ : RawRetirement.Event T ℝ≥0)

omit [DecidableEq T] in
theorem downward (mono : ∀t,Monotone (ports.adjust t)) : ∀t u v,u≤v → gate ports cuts a key book t v → gate ports cuts a key book t u := by
  intro t u v le passed
  classical
  change ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports a key book.next) t v=true at passed
  change ClosedPhysicalRoot.gate ports cuts (ClosedPhysicalRoot.event ports a key book.next) t u=true
  apply decide_eq_true
  exact (of_decide_eq_true passed).imp_right (fun h => ⟨h.1,(cuts (ports.ticket t)).downward (mono t le) h.2⟩)

theorem done_eq :
    (ClosedPhysicalRoot.work ports business cuts a key book).1.physical.bank.done=
      (run (gate ports cuts a key book) business.internal business.tickets business.tickets.length book.physical.bank).done := by
  let f := ClosedPhysicalRoot.event ports a key book.next
  exact GlobalIncidences.deliver_done business f _ _

theorem changed (mono : ∀t,Monotone (ports.adjust t)) (t : T) (listed : t∈business.tickets) (z : ℝ≥0)
    (known : book.physical.bank.raw t=some z) (passed : gate ports cuts a key book t z) :
    ((ClosedPhysicalRoot.work ports business cuts a key book).1.physical.bank.done t).isSome=true := by
  rw [done_eq]
  exact due _ business.internal business.tickets (downward ports cuts a key book mono) _ t listed z known passed

theorem preserved (t : T) (z : ℝ≥0) (before : book.physical.bank.done t=some z) :
    (ClosedPhysicalRoot.work ports business cuts a key book).1.physical.bank.done t=some z := by
  rw [done_eq]
  exact ReadyItems.frozen (gate ports cuts a key book) business.internal business.tickets _ _ t z before

end UndirectedSSSP.NativeSoftBodyDueRetirement
