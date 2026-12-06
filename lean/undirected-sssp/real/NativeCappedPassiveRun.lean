import NativeCappedArchiveInvariant
import NativePassiveReceipts
import NativeCappedMemoryAdmission

/-! Retrospective passive payment on the actual capped execution:
charging the final list of physical callbacks proves exact retirement
at every earlier callback, including callbacks separated by a restart. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeCappedPassiveRun
open scoped NNReal
open NativePhysicalCalendar (Addressing Sample)
open NativeColdPhysical (physical)
open NativeColdProgram (Program)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeClockGaps (Anchors)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V} {src : V}
  {rows : PhysicalBusiness.GraphRows G point} {pts : Anchors A V} {h : Nat}
  (slots : Handles A h) (leaders : Array (Index h)) (selected : NativePassiveReceipts.Program rows src)

theorem root (j : NativeRootForest.Job A T) (book : Book A T) (valid : selected.Good book.physical)
    (adjust : ∀a,Monotone (j.location.ports.adjust a)) (code : Program G pts h k j.tree) :
    let start := NativeColdPhysical.mount slots (j.initial book)
    let out := (NativeCappedProgram.begin slots leaders j.location rows code (j.opening book) (j.cap book) start).1
    (∀x∈out.samples,selected.Paid j.location x) → selected.Good out.store.machine.body.physical ∧
      ∀x∈out.samples,selected.Complete j.location x := by
  intro start out
  let P := fun (b : Book A T) (xs : List (Sample A T j.tree)) => (∀x∈xs,selected.Paid j.location x) →
    selected.Good b.physical ∧ ∀x∈xs,selected.Complete j.location x
  have step : ∀site a cuts f (s : NativePhysicalCalendar.State A T j.tree),P s.book s.samples →
      let t := NativePhysicalCalendar.act j.location rows site a cuts f s; P t.book t.samples := by
    intro site a cuts f s before t charged
    let next := NativePassiveReceipts.snapshot j.location rows site a cuts f s
    have tape : t.samples=next::s.samples := rfl
    rw [tape] at charged
    have prior := before (fun x hx => charged x (List.mem_cons_of_mem _ hx))
    have callback := NativePassiveReceipts.callback selected j.location adjust site a cuts f s prior.1 (charged _ List.mem_cons_self)
    refine ⟨callback.1,?_⟩
    rw [tape]
    intro x member
    rcases List.mem_cons.mp member with rfl|old
    · exact callback.2
    · exact prior.2 _ old
  have init : P start.store.machine.body start.samples := fun _ => ⟨valid,fun _ h => by cases h⟩
  exact NativeCappedArchiveInvariant.run slots leaders j.location rows P step _ code _ _ _ start init

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCappedMemoryForest (Entry Trace)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "E" => Entry q p D δ ε slot
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
variable (sel : NativePassiveReceipts.Program (NativeCopiedReceipts.compiled (NativeMemoryRegistration.raw q p D δ ε slot)) q.source)

theorem entry (e : E) (previous : sel.Good e.before.physical) (paid : ∀x∈e.samples,sel.Paid e.job.original.location x) :
    sel.Good e.after.physical ∧ ∀x∈e.samples,sel.Complete e.job.original.location x := by
  let task := NativeCappedMemoryForest.task q p D δ ε slot e.job e.listed (code_ e.job e.listed).geometry.reserve
  have adjust : ∀a,Monotone (task.location.ports.adjust a) := by
    let j := e.job
    have listed : j∈(L).jobs := e.listed
    change ∀a,Monotone (j.original.location.ports.adjust a)
    obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
    obtain ⟨sites,has,eq⟩ := (NativeFiberJobs.shape ..).mp found
    rw [eq];exact fun a => NativeCopiedRows.adjust_order _ _ a
  have law := root (NativeColdMount.slots q p D δ ε slot e.job e.listed) (code_ e.job e.listed).code.leaders
    sel task e.before previous adjust (code_ e.job e.listed).code.program
  dsimp only [Entry.after,Entry.samples] at paid ⊢
  rw [e.entered] at paid ⊢
  exact law paid

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot)}
theorem trace (tr : Trace q p D δ ε slot js start log final_) (init : sel.Good start.physical)
    (paid : ∀e∈log,∀x∈e.samples,sel.Paid e.job.original.location x) :
    sel.Good final_.physical ∧ ∀e∈log,∀x∈e.samples,sel.Complete e.job.original.location x := by
  induction tr with
  | nil => exact ⟨init,fun _ h => by cases h⟩
  | skip j cold tail ih => exact ih init paid
  | step e tail ih =>
    have now := entry sel e init (paid e List.mem_cons_self)
    have future := ih now.1 (fun e he => paid e (List.mem_cons_of_mem _ he))
    refine ⟨future.1,?_⟩
    intro r found
    rcases List.mem_cons.mp found with rfl|later
    · exact now.2
    · exact future.2 _ later

end UndirectedSSSP.NativeCappedPassiveRun
