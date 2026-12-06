import NativeCappedBootUpper
import NativeSoftBodyObservations

/-! An observed leaf cannot cost more than its entry quote. The
ordinary and the inclusive-cap case use the actual pre-service lower
frontier. Physical deliveries and split administration only decrease the
pending key during the root. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeSoftBodyForce
open scoped NNReal
open NativeColdProgram (Program Window fresh)
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own)
open NativeCappedTemporalLayout (Layout)
open NativeCappedProgramRanges (Matches)
open NativeCappedTimelyReceipt (History)
open NativeCappedFrontierFloor (Above)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h))
open NativeCappedBootUpper (Upper)

omit [DecidableEq T] in
theorem whole (j : NativeRootForest.Job A T) (business : NativeCappedKernel.Visitor A T j.tree h)
    (book : ClosedPhysicalRoot.Book A T) (p : Program G pts h k j.tree) (shape : Shape slots leaders k p j.location.handle)
    (layout : Layout slots k p j.location.handle) (fit : Matches k p (NativeColdBuild.full h))
    (P : State A T j.tree h→Prop) (law : NativeCappedFrontierDispatch.Business slots j.location.handle j.location.address
      business P) (initial : P (NativeColdPhysical.mount slots (j.initial book))) :
    P (NativeCappedKernel.begin slots leaders business p (j.opening book) (j.cap book) (NativeColdPhysical.mount slots (j.initial book))).1 := by
  let win : Window := ⟨none,.root (j.opening book) (j.cap book)⟩
  let path : NativeClockPhysical.Path j.tree j.tree := ⟨id,id⟩
  let zone := NativeColdBuild.full h
  let state := NativeColdPhysical.mount slots (j.initial book)
  obtain ⟨a,member⟩ := ArchiveRoot.occupied j.handles
  have range := ArchiveRoot.inside j.handles (j.quote book) a member
  have bounded : j.opening book≤(j.cap book).endpoint := range.1.trans range.2
  have due : NativeSchedule.Contains win.2.lo win.2.hi (j.opening book) := ⟨le_rfl,bounded⟩
  have mounted := NativeColdPhysical.first slots (j.initial book)
  have fences := NativeCappedFenceCache.initial k p zone fit (j.opening book) (NativeCappedRoots.whole _)
  have done_ := NativeCappedFrontierExecution.run slots leaders j.location.handle j.location.address _ P law k p zone _ shape layout fit
    win path (fun _ => rfl) (fun _ _ => rfl) (fresh k p (j.opening book)) state (fun _ => False) mounted.2 fences bounded
    (.inl ⟨_,rfl,due,fun _ _ => rfl⟩) (fun a ⟨x,named⟩ _ => (j.initial_key_inside book x a named).1) initial
  exact done_.1

section Actual
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalCalendar (Sample)
open NativeCappedShape (Own)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner bank visitor begin)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "task" => NativeCappedMemoryForest.task q p D δ ε slot

local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

open NativeSoftBodyEntries (Entry)
open NativeSoftBodyIndexedRoots (run spec)
local notation "E" => Entry q p D δ ε slot

theorem upper (e : E) :
    let compiled := program e.job e.listed
    let job := task e.job e.listed compiled.geometry.reserve
    Upper (job.quote e.before) e.state := by
  intro compiled job
  let j := e.job
  let slots := NativeColdMount.slots q p D δ ε slot j e.listed
  let fam := NativeSoftBodyRecords.selected q p D δ ε slot j
  let visit := visitor q p D δ ε slot j e.listed
  let P_ (s : NativeColdPhysical.State H H j.original.tree (NativeColdLeaves.width j.original.tree)) :=
    History j.original.location (job.opening e.before) (physical s) ∧ Upper (job.quote e.before) s
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b eq
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j e.listed a,(L).templates j e.listed b] at eq
    exact Copy.index_injective (Fin.ext eq)
  have H_ := NativeSoftBodyBusiness.business slots j.original.location (rows) (bank q p D δ ε slot) (owner (T)) (job.opening e.before)
    (NativeCappedStart.registered q p D δ ε slot j e.listed) inj (NativeColdMount.inverse q p D δ ε slot j e.listed)
  have law : NativeCappedFrontierDispatch.Business slots j.original.location.handle j.original.location.address visit P_ := by
    refine ⟨H_.roster,H_.bank,H_.exterior,H_.inverse,fun drop old => ⟨H_.admin drop old.1,NativeCappedBootUpper.admin _ drop old.2⟩,?_⟩
    intro x tag cmd cuts s old floor
    obtain ⟨ok,next⟩ := H_.leaf x cmd cuts s old.1 floor
    exact ⟨⟨ok,NativeCappedBootUpper.leaf slots j.original.location (fam x) _ x cmd cuts s old.2 floor⟩,next⟩
  obtain ⟨⟨shape⟩,layout,fits⟩ := NativeSoftBodyCalendar.obligations q p D δ ε slot j e.listed
  have first : P_ (NativeColdPhysical.mount slots (job.initial e.before)) :=
    ⟨⟨NativeCappedOfferBook.initial job e.before,(fun _ no => by cases no),(fun _ no => by cases no)⟩,fun _ => le_rfl,fun _ no => by cases no⟩
  rw [e.executed]
  exact (whole slots compiled.code.leaders job visit e.before compiled.code.program shape layout fits P_ law first).2

variable {q p D δ ε slot} {a : Handle q D} {compare : DecidableLE ℝ}
open NativeSoftBodyObservations (Seen)
theorem quote_upper (x : Seen q p D δ ε slot compare a) :
    let job := task x.root.job x.root.listed (program x.root.job x.root.listed).geometry.reserve
    x.sample.reading.event.key≤job.quote x.root.before a := by
  have priced := upper q p D δ ε slot x.root
  have found := priced.2 x.sample x.archived
  rw [x.handle] at found
  exact found

private theorem current_force (address : Nat) (force : ℝ) (os : List ProxyCalendar.Offer) :
    ScalarExecution.current address force os≤force := by
  induction os with
  | nil => exact le_rfl
  | cons _ _ ih => rw [ScalarExecution.current];split
                   · exact (min_le_right _ _).trans ih
                   · exact ih

theorem force_upper (x : Seen q p D δ ε slot compare a) :
    x.sample.reading.event.key≤NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p)
      (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role :=
  (quote_upper x).trans (current_force _ _ _)

end Actual
end UndirectedSSSP.NativeSoftBodyForce
