import NativeCappedArchiveInvariant
import NativeReadyChronology
import NativeCappedMemoryTrace

/-! An independently registered once-only item stays fresh outside its
own root. At that root the capped executor remembers the actual first
purchaser, its retired price, and its originally emitted tagged offers. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeCappedPurchasedItems
open scoped NNReal
open NativePhysicalCalendar (Addressing)
open NativeColdPhysical (physical)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open ClosedPhysicalRoot (Book)
open NativeColdProgram (Program)
open NativeSplitBlocks (Index)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V}
  {rows : GraphRows G point} {pts : Anchors A V} {full : MarkTree.Tree ℝ} {h : Nat}
  (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (item : ReadyItems.Registration rows)

theorem transfer {s t : NativePhysicalCalendar.State A T full} (hb : s.book=t.book) (hs : s.samples=t.samples)
    (hist : NativeReadyChronology.History item loc s) : NativeReadyChronology.History item loc t := by
  constructor
  · rw [←hs,←hb];exact hist.permanent
  · rw [←hs,←hb];exact hist.consumed
  · rw [←hs,←hb];exact hist.observed

theorem root (j : NativeRootForest.Job A T) (book : Book A T) (fresh : item.id∉book.physical.spent)
    (code : Program G pts h k j.tree) :
    let start := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedProgram.begin slots leaders j.location rows code (j.opening book) (j.cap book) start).1
    NativeReadyChronology.History item j.location (physical out) := by
  intro start out
  let P := fun (b : Book A T) (xs : List (NativePhysicalCalendar.Sample A T j.tree)) =>
    ∀t : NativePhysicalCalendar.State A T j.tree,t.book=b → t.samples=xs → NativeReadyChronology.History item j.location t
  have commit : ∀site a cuts f (st : NativePhysicalCalendar.State A T j.tree),P st.book st.samples →
      let o := NativePhysicalCalendar.act j.location rows site a cuts f st; P o.book o.samples := by
    intro site a cuts f st old o t hb hs
    exact transfer j.location item hb.symm hs.symm (NativeReadyChronology.commit item j.location site a cuts f st (old st rfl rfl))
  have init : P start.store.machine.body start.samples := by
    intro t hb hs
    have empty : t.samples=[] := hs
    have initial : t.book=book := hb
    constructor
    · simp [empty]
    · intro used;exact (fresh (initial ▸ used)).elim
    · simp [empty]
  have result : P out.store.machine.body out.samples := NativeCappedArchiveInvariant.run slots leaders j.location rows P commit
    _ code _ _ _ start init
  exact result (physical out) rfl rfl

theorem other (j : NativeRootForest.Job A T) (book : Book A T) (fresh : item.id∉book.physical.spent)
    (apart : j.id≠item.root) (code : Program G pts h k j.tree) :
    let start := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedProgram.begin slots leaders j.location rows code (j.opening book) (j.cap book) start).1
    item.id∉out.store.machine.body.physical.spent := by
  intro start out
  apply NativeCappedBookExecution.run slots leaders j.location rows (fun b => item.id∉b.physical.spent) _ _ code _ _ _ start fresh
  intro cuts a z b old used
  let c := ClosedPhysicalRoot.event j.location.ports a z b.next
  let snap := rows.passive (ClosedPhysicalRoot.gate j.location.ports cuts) c b.physical
  have drain := ReadyItems.drain rows item c snap (fun y => cuts (j.location.ports.destination y))
  rcases drain.1.mp used with prior|⟨matching,_,_⟩
  · exact old prior
  · exact apart matching.2.1

end UndirectedSSSP.NativeCappedPurchasedItems
