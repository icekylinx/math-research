import NativeOrdinaryIngressFrontier
import NativeActivePropagation
import DirectReceipts

/-! One delivered direct price controls the physical key and every later reading of its recipient. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWatchedPrice
open scoped NNReal
open OriginalOutput (Graph)
open NativeColdPhysical (State physical)
open NativePhysicalCalendar (Addressing Sample)
open NativeOrdinaryService (Seed offer)
open NativeCappedFrontierFloor (Above)
open PhysicalBusiness (GraphRows Body)
variable {V Id : Type} {G : Graph V ℝ≥0 Id} {k h : Nat} {point : Fin k→V} {t : MarkTree.Tree ℝ}
variable (slot : NativeColdOffers.Handles (Fin k) h) (loc : Addressing (Fin k) (Fin k) t) (rows : GraphRows G point)
local notation "S" => State (Fin k) (Fin k) t h
variable (a : Fin k) (d : ℝ≥0) (stamp : Nat)

def Holds (s : S) : Prop :=
  s.store.machine.key a≤(d:ℝ) ∧ DirectReceipts.Covers s.store.machine.body.physical a .direct d ∧
  ∀x∈s.samples,x.handle=a→stamp≤x.reading.event.serial →
    x.reading.event.key≤(d:ℝ) ∧ DirectReceipts.Covers x.before a .direct d

theorem initial (s : S) (z : Seed k) (dest : z.target=a) (price : z.price=d)
    (reached : s.store.machine.reached a≤(d:ℝ)) (floor : z.floor≤(d:ℝ))
    (past : ∀x∈s.samples,x.reading.event.serial<s.store.machine.body.next) :
    Holds a d s.store.machine.body.next (offer slot s z) := by
  subst a
  subst d
  refine ⟨?_,?_,?_⟩
  · simp only [offer,NativeColdOffers.machine,WindowExhaustion.update,ite_true]
    exact (min_le_right _ _).trans (max_le reached (max_le floor le_rfl))
  · simp only [offer,NativeColdOffers.machine,WindowExhaustion.update]
    exact ExteriorWrites.put_writes _ z.target .direct z.price
  · intro x listed _ future
    exact False.elim ((not_lt_of_ge future) (past x listed))

theorem shrink {s u : S} (drops : NativeCappedKeyDrops.Drops s u) (old : Holds a d stamp s) : Holds a d stamp u := by
  refine ⟨(drops.keys a).trans old.1,?_,?_⟩
  · rw [drops.book]
    exact old.2.1
  · rw [drops.samples]
    exact old.2.2

theorem seeded (s : S) (zs : List (Seed k)) (old : Holds a d stamp s) :
    Holds a d stamp (zs.foldl (offer slot) s) := by
  induction zs generalizing s with
  | nil => exact old
  | cons z zs ih =>
    apply ih (offer slot s z)
    refine ⟨?_,?_,old.2.2⟩
    · by_cases eq : a=z.target
      · subst a
        simp only [offer,NativeColdOffers.machine,WindowExhaustion.update,ite_true]
        exact (min_le_left _ _).trans old.1
      · simpa [offer,NativeColdOffers.machine,WindowExhaustion.update,eq] using old.1
    · simp only [offer,NativeColdOffers.machine,WindowExhaustion.update]
      exact ExteriorWrites.put_keeps _ z.target .direct z.price a .direct d old.2.1

theorem committed (s : S) (x : MarkTree.Site t) (who : Fin k) (cuts : MarkTree.Site t→NativeCuts.Cut ℝ)
    (z : ℝ) (cheap : who=a→z≤(d:ℝ)) (old : Holds a d stamp s) :
    Holds a d stamp (NativeColdPhysical.callback slot loc rows x who cuts
      (ClosedPhysicalRoot.event loc.ports who z s.store.machine.body.next) s) := by
  let book := s.store.machine.body
  let f := ClosedPhysicalRoot.event loc.ports who z book.next
  let cut := NativePhysicalCalendar.cutsFor loc cuts
  let work := ClosedPhysicalRoot.work loc.ports rows cut who z book
  let middle := {s.store.machine with body:=work.1,finished:=fun b => b==who || s.store.machine.finished b}
  let next := NativeColdPhysical.callback slot loc rows x who cuts f s
  have same := NativeCappedKeyDrops.callback slot loc rows x who cuts f s
  have keys := congrArg (fun v => v.machine.key a) same
  have bodies := congrArg NativePhysicalCalendar.State.book same
  have samples := congrArg NativePhysicalCalendar.State.samples same
  have book_ := NativePhysicalCalendar.act_book loc rows x who cuts f (physical s)
  refine ⟨?_,?_,?_⟩
  · change (physical next).machine.key a≤_
    rw [keys]
    exact ((NativeCappedOfferBook.delivered middle work.2).2.1 a).trans old.1
  · change DirectReceipts.Covers (physical next).book.physical a .direct d
    rw [bodies,book_]
    let snapshot := rows.passive (ClosedPhysicalRoot.gate loc.ports cut) f book.physical
    exact ExteriorWrites.sends_keep f snapshot (fun y => cut (loc.ports.destination y)) rows.batches
      (snapshot,[]) a .direct d (DirectReceipts.passive rows _ f _ a .direct d old.2.1)
  · intro e listed belongs future
    change e∈(physical next).samples at listed
    rw [samples] at listed
    rcases List.mem_cons.mp listed with rfl|past
    · exact ⟨cheap belongs,old.2.1⟩
    · exact old.2.2 _ past belongs future

theorem leaf (x : MarkTree.Site t) (p : NativeClockMachine.Parent tag) (cuts : MarkTree.Site t→NativeCuts.Cut ℝ)
    (s : S) (old : Holds a d stamp s) (front : ∀y,loc.handle x=some y→Above y p.lo s) :
    Holds a d stamp (NativeColdObservation.visit slot loc rows x p cuts s).1 := by
  unfold NativeColdObservation.visit
  cases name : loc.handle x with
  | none => exact old
  | some who =>
    dsimp only
    cases used : s.store.machine.finished who with
    | true => exact old
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases yes : NativeColdObservation.selected p (s.store.machine.key who) with
      | none => exact old
      | some z =>
        apply committed slot loc rows a d stamp s x who cuts z _ old
        rintro rfl
        exact (NativeCappedEvents.timely p _ z (front _ name used) yes).trans old.1

end UndirectedSSSP.NativeOrdinaryWatchedPrice
