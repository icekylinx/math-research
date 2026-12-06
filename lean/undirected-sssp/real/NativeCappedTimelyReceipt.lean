import NativeCappedLeafEffects
import NativeCappedReceipts
import NativeCappedEvents
import NativeCappedFrontierFloor

/-! An actual leaf whose pending key lies above its incoming boundary
publishes no later than every addressed scalar from an earlier serial.
The same terminal operation advances every remaining pending leaf key
to the upper boundary, including an open-cut equality. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedTimelyReceipt

open scoped NNReal
open NativeColdPhysical (State physical)
open NativeClockMachine (Parent)
open NativeCappedFrontierFloor (Above)
open NativePhysicalCalendar (Addressing)
open NativeCappedOfferBook (StateBound)
open NativeCappedKeyDrops (Drops)
open NativeCuts (Cut)
open NativeColdOffers (Handles)
open MarkTree (Site)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {point : T → V}
variable (loc : Addressing A T full) (opening : ℝ)

structure History (s : NativePhysicalCalendar.State A T full) : Prop where
  pending : StateBound loc opening s
  serial : ∀x∈s.samples,x.reading.event.serial<s.book.next
  received_bound : ∀x∈s.samples,∀o∈s.book.offers,o.sentAt<x.reading.event.serial → o.targetRoot=loc.ports.root →
    o.destination=x.reading.event.address → x.reading.event.key≤max opening o.scalar

theorem shrink {s t : State A T full h} (drop : Drops s t) (prior : History loc opening (physical s)) :
    History loc opening (physical t) := by
  refine ⟨⟨fun a => (congrFun drop.reached a).trans (prior.pending.1 a),?_⟩,?_,?_⟩
  · intro o present root a addr
    change o∈t.store.machine.body.offers at present
    rw [drop.book] at present
    exact (drop.keys a).trans (prior.pending.2 o present root a addr)
  · intro x present
    change x∈t.samples at present
    rw [drop.samples] at present
    change _<t.store.machine.body.next
    rw [drop.book];exact prior.serial x present
  · intro x present o listed
    change x∈t.samples at present
    rw [drop.samples] at present
    change o∈t.store.machine.body.offers at listed
    rw [drop.book] at listed
    exact prior.received_bound x present o listed

theorem beyond (hi : Cut ℝ) (u : ℝ) (late : ¬hi.Admits u) : hi.endpoint≤u := by
  by_contra! early
  cases closed : hi.closed <;> simp [Cut.Admits,closed,early.le,not_le.mpr early] at late

variable [DecidableEq A] [DecidableEq T] (rows : GraphRows G point)
variable (reg : NativePrices.Registered loc.ports rows) (inj : Function.Injective (fun a => (loc.ports.template a).address))
include reg inj in
theorem publish (s : NativePhysicalCalendar.State A T full) (x : Site full) (a : A) (p : Parent tag)
    (cuts : Site full → Cut ℝ) (z : ℝ) (chosen : NativeColdObservation.selected p (s.machine.key a)=some z)
    (low : p.lo≤s.machine.key a) (old : History loc opening s) :
    let fire := ClosedPhysicalRoot.event loc.ports a z s.book.next
    History loc opening (NativePhysicalCalendar.act loc rows x a cuts fire s) := by
  intro fire
  let out := NativePhysicalCalendar.act loc rows x a cuts fire s
  have tr := NativeCappedOfferBook.callback loc rows reg inj opening z x a cuts s
  refine ⟨tr.2.2 old.pending,?_,?_⟩
  · intro y mem
    rcases List.mem_cons.mp mem with rfl|known
    · exact tr.1 ▸ Nat.lt_succ_self _
    · exact (old.serial y known).trans (tr.1 ▸ Nat.lt_succ_self _)
  · intro y mem o found earlier root addr
    rcases List.mem_cons.mp mem with rfl|known
    · exact (NativeCappedEvents.timely p _ z low chosen).trans
        (old.pending.2 o (tr.2.1 o found earlier) root a addr)
    · exact old.received_bound y known o (tr.2.1 o found (earlier.trans (old.serial y known))) earlier root addr

variable (slots : Handles A h)
include reg inj in
theorem leaf (x : Site full) (p : Parent tag) (cuts : Site full → Cut ℝ) (s : State A T full h)
    (prior : History loc opening (physical s)) (future : ∀a,loc.handle x=some a → Above a p.lo s) :
    let out := (NativeColdObservation.visit slots loc rows x p cuts s).1
    History loc opening (physical out) ∧ ∀a,loc.handle x=some a → Above a p.hi.endpoint out := by
  intro out
  cases who : loc.handle x with
  | none => simp [out,NativeColdObservation.visit,who,prior]
  | some b =>
    cases done_ : s.store.machine.finished b with
    | true =>
      refine ⟨by simpa [out,NativeColdObservation.visit,who,done_] using prior,?_⟩
      intro a which
      obtain rfl := Option.some.inj which
      simp [Above,out,NativeColdObservation.visit,who,done_]
    | false =>
      have floor := future b who done_
      cases choice : NativeColdObservation.selected p (s.store.machine.key b) with
      | none =>
        have miss : ¬p.hi.Admits (s.store.machine.key b) := by
          intro yes
          simp [NativeColdObservation.selected,show NativeSchedule.Contains p.lo p.hi (s.store.machine.key b) from ⟨floor,yes⟩] at choice
        refine ⟨by simpa [out,NativeColdObservation.visit,who,done_,choice] using prior,?_⟩
        intro a which;obtain rfl := Option.some.inj which
        intro _;simpa [out,NativeColdObservation.visit,who,done_,choice] using beyond p.hi _ miss
      | some z =>
        let fire := ClosedPhysicalRoot.event loc.ports b z s.store.machine.body.next
        have eq : out=NativeColdPhysical.callback slots loc rows x b cuts fire s := by simp [out,NativeColdObservation.visit,who,done_,choice,fire]
        rw [eq]
        constructor
        · rw [NativeCappedKeyDrops.callback];exact publish loc opening rows reg inj _ x b p cuts z choice floor prior
        · intro a which;obtain rfl := Option.some.inj which
          have retired := NativeCappedLeafEffects.observation slots loc rows x p cuts s b
          have result : (NativeColdObservation.visit slots loc rows x p cuts s).2=none := by simp [NativeColdObservation.visit,who,done_,choice]
          rw [who,result] at retired
          have full : (NativeColdPhysical.callback slots loc rows x b cuts fire s).store.machine.finished b=true := by simpa [←eq,out] using retired
          intro still;rw [full] at still;contradiction

end UndirectedSSSP.NativeCappedTimelyReceipt
