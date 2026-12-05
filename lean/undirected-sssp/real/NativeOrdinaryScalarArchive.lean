import NativeOrdinaryScalarOffers
import NativeOrdinaryTightRead
import NativeOrdinaryHandlePivot
import NativeCappedEvents

/-! Carry real sample serials, writer receipts and ambient price lower bounds across the physical callback. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryScalarArchive
open scoped NNReal
open NativeClockGaps (Route)
open NativeOrdinaryService (Receipt Seed offer begin Session Ready)
open PhysicalBusiness (Body Feasible)
open OriginalOutput (Graph OriginalWalk)
open ProxyCalendar (Fire)
set_option quotPrecheck false
set_option maxHeartbeats 60000
set_option pp.maxSteps 1800
variable {V I W D : Type} {k m w : Nat} (G : Graph V ℝ≥0 I) (sites : Fin k→V)
  (rows : Vector (NativeSubatomBusinessRows.Wire (Fin k) m) w) (root : Fin k→Nat)
variable {ambient : Graph W ℝ≥0 D} {src : W} {point : Fin k→W}
variable (witness : ∀i,Route ambient (point (rows.get i).tail) (point (rows.get i).head) (rows.get i).weight)
local notation "bank" => NativeOrdinaryWriters.writers G sites rows root
local notation "batch" => NativeOrdinaryWriters.batch G sites rows root
local notation "good" => Feasible ambient src point


variable (active : Nat) (fallback : Fin k) (dist : W→ℝ≥0)
variable (metric : ∀x,OriginalOutput.IsDistance ambient src x (dist x))
local notation "port" => NativeOrdinaryWriters.ports root active fallback
local notation "cost" => fun (a : Fin k) => (dist (point a):ℝ)

variable {t : MarkTree.Tree ℝ} (name : MarkTree.Site t→Option (Fin k)) (address : Fin k→MarkTree.Site t)
local notation "loc" => (⟨port,name,address⟩ : NativePhysicalCalendar.Addressing (Fin k) (Fin k) t)
local notation "records" => NativeOrdinaryTightRead.Records (ambient:=ambient) (src:=src) (point:=point) G sites rows root dist name

include witness in
theorem committed (x : MarkTree.Site t) (a : Fin k) (at_ : name x=some a)
    (cuts : MarkTree.Site t→NativeCuts.Cut ℝ) (fire : Fire) (s : NativePhysicalCalendar.State (Fin k) (Fin k) t)
    (paid : cost a≤fire.key) (old : records s.book s.samples) :
    let out := NativePhysicalCalendar.act loc bank x a cuts fire s
    records out.book out.samples := by
  let b := s.book
  let front := NativePhysicalCalendar.cutsFor loc cuts
  let f := ClosedPhysicalRoot.event port a fire.key b.next
  let observed : NativePhysicalCalendar.Sample (Fin k) (Fin k) t :=
    ⟨a,⟨f,x,cuts⟩,b.physical,b.physical⟩
  dsimp only
  rw [NativePhysicalCalendar.act_book]
  change records (ClosedPhysicalRoot.work port bank front a fire.key b).1 (observed::s.samples)
  refine ⟨?_,DirectReceipts.commit port bank front a fire.key b old.writes,?_,?_⟩
  · exact NativeOrdinaryServiceSound.deliver G sites rows root witness f b.physical
      (fun y => front ((port).destination y)) old.costs
  · intro e present
    rcases List.mem_cons.mp present with rfl|past
    · exact ⟨at_,rfl,rfl,paid,old.costs,List.mem_cons_self ..⟩
    · obtain ⟨n,id_,same,lower,walk,logged⟩ := old.actual e past
      exact ⟨n,id_,same,lower,walk,List.mem_cons_of_mem _ logged⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_,old.order⟩
    intro e past
    obtain ⟨_,_,_,_,_,logged⟩ := old.actual e past
    exact old.writes.earlier _ logged

def Valid (s : NativePhysicalCalendar.State (Fin k) (Fin k) t) :=
  (∀a,cost a≤s.machine.key a) ∧ records s.book s.samples

include metric witness in
theorem acted (x : MarkTree.Site t) (a : Fin k) (at_ : name x=some a)
    (cuts : MarkTree.Site t→NativeCuts.Cut ℝ) (fire : Fire) (s : NativePhysicalCalendar.State (Fin k) (Fin k) t)
    (paid : cost a≤fire.key) (old : Valid (ambient:=ambient) (src:=src) (point:=point) G sites rows root dist name s) :
    Valid (ambient:=ambient) (src:=src) (point:=point) G sites rows root dist name
      (NativePhysicalCalendar.act loc bank x a cuts fire s) := by
  constructor
  · let front := NativePhysicalCalendar.cutsFor loc cuts
    let work := ClosedPhysicalRoot.work port bank front a fire.key s.book
    let updated := {s.machine with body := work.1, finished := fun b => b==a || s.machine.finished b}
    have priced := NativeOrdinaryScalarOffers.written G sites rows root witness active fallback dist metric front a fire.key s.book old.2.costs
    exact NativeOrdinaryHandlePivot.updated (cost) work.2 updated old.1 priced
  · exact committed G sites rows root witness active fallback dist name address x a at_ cuts fire s paid old.2

include metric witness in
theorem leaf (slots : NativeColdOffers.Handles (Fin k) h) (x : MarkTree.Site t) (p : NativeClockMachine.Parent tag)
    (cuts : MarkTree.Site t→NativeCuts.Cut ℝ) (s : NativeColdPhysical.State (Fin k) (Fin k) t h)
    (cap : ∀a,name x=some a → cost a≤p.cap)
    (old : Valid (ambient:=ambient) (src:=src) (point:=point) G sites rows root dist name (NativeColdPhysical.physical s)) :
    Valid (ambient:=ambient) (src:=src) (point:=point) G sites rows root dist name
      (NativeColdPhysical.physical (NativeColdObservation.visit slots loc bank x p cuts s).1) := by
  unfold NativeColdObservation.visit
  cases who : (loc).handle x with
  | none => exact old
  | some a =>
    dsimp only
    cases used : s.store.machine.finished a with
    | true => exact old
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases found : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => exact old
      | some z =>
        let fire := ClosedPhysicalRoot.event port a z s.store.machine.body.next
        change Valid (ambient:=ambient) (src:=src) (point:=point) G sites rows root dist name
          (NativeColdPhysical.physical (NativeColdPhysical.callback slots loc bank x a cuts fire s))
        rw [NativeCappedKeyDrops.callback]
        exact acted G sites rows root witness active fallback dist metric name address x a who cuts fire
          (NativeColdPhysical.physical s) (NativeCappedEvents.lower p _ z _ found (old.1 a) (cap a who)) old

end UndirectedSSSP.NativeOrdinaryScalarArchive
