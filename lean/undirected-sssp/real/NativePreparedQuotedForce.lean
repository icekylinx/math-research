import NativePreparedQuotedRouting
import NativeSoftBodyForce
import NativePreparedQuotedCalendar
import NativeCappedBootUpper
import NativePreparedQuotedObservations

/-! Correctness with independently prepared certified root itineraries.

 An observed leaf cannot cost more than its entry quote. The
ordinary and the inclusive-cap case use the actual pre-service lower
frontier. Physical deliveries and split administration only decrease the
pending key during the root. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativePreparedQuotedForce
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

section Actual
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativePhysicalCalendar (Sample)
open NativeCappedShape (Own)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeSoftBodyMemory (owner)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

local notation "reserve" => fun (j : J) (listed : j∈(L).jobs) =>
  NativePhysicalReserveTable.reserve (fun a b => (routing j listed a b).leg)
    j.original.tree j.original.location.handle
local notation "task" => NativePreparedQuotedLayout.task q p D cfg

local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

open NativePreparedQuotedEntries (Entry)
open NativePreparedQuotedAgenda (run spec)
local notation "E" => Entry q p D cfg routing

theorem upper (e : E) :
    let oldJob := task e.job e.listed (reserve e.job e.listed)
    Upper (oldJob.quote e.before) e.state := by
  intro oldJob
  let j := e.job
  let slots := NativePreparedQuotedLayout.slots q p D cfg j e.listed
  let loc := NativePreparedQuotedService.location q p D cfg (routing j e.listed) j e.listed
  let fam := NativeSoftBodyBusiness.atSite loc (rows) (NativePreparedQuotedLayout.bank q p D cfg) (owner (T))
  let code := NativePreparedQuotedService.compile q p D cfg (routing j e.listed) j e.listed
  let job := NativePreparedQuotedCalendar.job q p D cfg (routing j e.listed) j e.listed
  let visit := NativePreparedQuotedService.visitor q p D cfg (routing j e.listed) j e.listed
  let P_ (s : NativeColdPhysical.State H H job.tree (NativeColdLeaves.width j.original.tree)) :=
    History loc (job.opening e.before) (physical s) ∧ Upper (job.quote e.before) s
  have inj : Function.Injective (fun a => (loc.ports.template a).address) := by
    intro a b eq
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j e.listed a,(L).templates j e.listed b] at eq
    exact Copy.index_injective (Fin.ext eq)
  have H_ := NativeSoftBodyBusiness.business slots loc (rows) (NativePreparedQuotedLayout.bank q p D cfg) (owner (T)) (job.opening e.before)
    (NativePreparedQuotedStart.registered q p D cfg j e.listed) inj (NativePreparedQuotedCalendar.inverse q p D cfg (routing j e.listed) j e.listed)
  have law : NativeCappedFrontierDispatch.Business slots loc.handle loc.address visit P_ := by
    refine ⟨H_.roster,H_.bank,H_.exterior,H_.inverse,fun drop old => ⟨H_.admin drop old.1,NativeCappedBootUpper.admin _ drop old.2⟩,?_⟩
    intro x tag cmd cuts s old floor
    obtain ⟨ok,next⟩ := H_.leaf x cmd cuts s old.1 floor
    exact ⟨⟨ok,NativeCappedBootUpper.leaf slots loc (fam x) _ x cmd cuts s old.2 floor⟩,next⟩
  obtain ⟨shape⟩ := NativePreparedQuotedRecords.shaped q p D cfg (routing j e.listed) j e.listed
  obtain ⟨layout,fits⟩ := NativePreparedQuotedCalendar.ranges q p D cfg (routing j e.listed) j e.listed
  have first : P_ (NativeColdPhysical.mount slots (job.initial e.before)) :=
    ⟨⟨NativeCappedOfferBook.initial job e.before,(fun _ no => by cases no),(fun _ no => by cases no)⟩,fun _ => le_rfl,fun _ no => by cases no⟩
  have bound := (NativeSoftBodyForce.whole slots code.leaders job visit e.before code.program shape layout fits P_ law first).2
  rw [e.executed]
  refine ⟨bound.1,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (NativeRetimeProjection.member (NativePreparedQuotedService.payment q p D cfg (routing j e.listed) j e.listed)
    (NativePreparedQuotedService.execute q p D cfg (routing j e.listed) j e.listed e.before).1 x).mp hx
  exact bound.2 y hy

variable {q p D cfg routing} {a : Handle q D} {compare : DecidableLE ℝ}
open NativePreparedQuotedObservations (Seen)
theorem quote_upper (x : Seen q p D cfg routing compare a) :
    let job := task x.root.job x.root.listed (reserve x.root.job x.root.listed)
    x.sample.reading.event.key≤job.quote x.root.before a := by
  have priced := upper q p D cfg routing x.root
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

theorem force_upper (x : Seen q p D cfg routing compare a) :
    x.sample.reading.event.key≤NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p)
      (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role :=
  (quote_upper x).trans (current_force _ _ _)

end Actual
end UndirectedSSSP.NativePreparedQuotedForce
