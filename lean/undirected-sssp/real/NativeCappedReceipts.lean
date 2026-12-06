import NativeCappedKeyDrops

/-! Recover the pending raw key at each published physical callback
and the real parent selection which produced it. Every addressed offer
with an earlier serial bounds that pending key, including offers from
the incoming book. Later offers do not retroactively bound an event. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedReceipts

open scoped NNReal
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing Sample)
open NativeCappedOfferBook (StateBound)
open NativeCappedKeyDrops (Drops)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
open ProxyCalendar (Offer)
open MarkTree (Site)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {point : T → V} {pts : Anchors A V}
variable (loc : Addressing A T full) (opening : ℝ)

def Received (book : Book A T) (x : Sample A T full) :=
  ∃(tag : Option ℝ) (p : Parent tag) (before : NativePhysicalCalendar.State A T full),
    x.before=before.book.physical ∧ before.machine.finished x.handle=false ∧ before.book.next=x.reading.event.serial ∧
    NativeColdObservation.selected p (before.machine.key x.handle)=some x.reading.event.key ∧
    ∀o∈book.offers,o.sentAt<x.reading.event.serial → o.targetRoot=loc.ports.root →
      o.destination=(loc.ports.template x.handle).address → before.machine.key x.handle≤max opening o.scalar

structure History (s : NativePhysicalCalendar.State A T full) : Prop where
  pending : StateBound loc opening s
  past : ∀x∈s.samples,x.reading.event.serial<s.book.next ∧ Received loc opening s.book x

theorem shrink {s t : State A T full h} (lower : Drops s t) (old : History loc opening (physical s)) :
    History loc opening (physical t) := by
  refine ⟨⟨fun a => (congrFun lower.reached a).trans (old.pending.1 a),?_⟩,?_⟩
  · intro o stored root a addr
    change o∈t.store.machine.body.offers at stored
    rw [lower.book] at stored
    exact (lower.keys a).trans (old.pending.2 o stored root a addr)
  · intro x member
    change x.reading.event.serial<t.store.machine.body.next ∧ Received loc opening t.store.machine.body x
    rw [lower.book]
    change x∈t.samples at member
    rw [lower.samples] at member
    exact old.past x member

variable [DecidableEq A] [DecidableEq T] (rows : PhysicalBusiness.GraphRows G point)
variable (reg : NativePrices.Registered loc.ports rows) (inj : Function.Injective (fun a => (loc.ports.template a).address))
include reg inj in
theorem publish (s : NativePhysicalCalendar.State A T full) (x : Site full) (a : A) (p : Parent tag)
    (cuts : Site full → NativeCuts.Cut ℝ) (z : ℝ) (new_ : s.machine.finished a=false)
    (chosen : NativeColdObservation.selected p (s.machine.key a)=some z) (old : History loc opening s) :
    let f := ClosedPhysicalRoot.event loc.ports a z s.book.next
    History loc opening (NativePhysicalCalendar.act loc rows x a cuts f s) := by
  intro f
  let out := NativePhysicalCalendar.act loc rows x a cuts f s
  have step := NativeCappedOfferBook.callback loc rows reg inj opening z x a cuts s
  refine ⟨step.2.2 old.pending,?_⟩
  intro y written
  rcases List.mem_cons.mp written with rfl|member
  · change s.book.next<out.book.next ∧ _
    refine ⟨step.1 ▸ Nat.lt_succ_self _,tag,p,s,rfl,new_,rfl,chosen,?_⟩
    intro o present timed root addr
    exact old.pending.2 o (step.2.1 o present timed) root a addr
  · obtain ⟨prior,kind,win,before,snapshot,unused,serial,time,offers⟩ := old.past y member
    exact ⟨prior.trans (step.1 ▸ Nat.lt_succ_self _),kind,win,before,snapshot,unused,serial,time,
      fun o here earlier => offers o (step.2.1 o here (earlier.trans prior)) earlier⟩

variable (slots : Handles A h)
include reg inj in
theorem leaf (s : State A T full h) (x : Site full) (p : Parent tag) (cuts : Site full → NativeCuts.Cut ℝ)
    (old : History loc opening (physical s)) :
    History loc opening (physical (NativeColdObservation.visit slots loc rows x p cuts s).1) := by
  unfold NativeColdObservation.visit
  cases name : loc.handle x with
  | none => exact old
  | some a =>
    dsimp only
    cases used : s.store.machine.finished a with
    | true => exact old
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases chosen : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
        change History loc opening (physical (NativeColdPhysical.callback slots loc rows x a cuts f s))
        rw [NativeCappedKeyDrops.callback]
        exact publish loc opening rows reg inj _ x a p cuts z used chosen old

end UndirectedSSSP.NativeCappedReceipts
