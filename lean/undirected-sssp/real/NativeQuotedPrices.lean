import NativeQuotedRouting
import NativeQuotedObservations
import NativeCappedMemoryPrices
import NativeQuotedMetricProgram
/-! Correctness with independently prepared certified root itineraries.

 Every opened capped root inherits the metric correctness of the
previous archive. Induction starts at the source copy's empty book,
so observations in the final execution have genuine role-price lower
bounds without any priced-input assumption. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeQuotedPrices
open scoped NNReal
open NativeQuotedForestEntries (Entry)
open NativeQuotedObservations (Seen)
open NativeQuotedForestAgenda (spec run)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open OriginalOutput (IsDistance)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
variable {routing : NativeQuotedRouting.Family q p D δ ε slot}
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "E" => Entry q p D δ ε slot routing
variable (dist : Fin q.addresses.size → ℝ≥0)
  (metric : ∀v, IsDistance (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source v (dist v))
local notation "M" => NativeCopiedRows.baselines (NativeGroupedSolve.geometry q p) dist metric (2*capacity q D)
local notation "Truth" => NativePrices.BookOK M G q.source Copy.site

theorem entry (e : E) (honest : Truth e.before) :
    NativeRolePrices.Priced (g:=G) (src:=q.source) (point:=Copy.site) M e.job.original.location (NativeColdPhysical.physical e.state) := by
  let j := e.job
  let loc := NativeQuotedMemoryService.location q p D δ ε slot (routing j e.listed) j e.listed
  let code := NativeQuotedMemoryService.compile q p D δ ε slot (routing j e.listed) j e.listed
  let slots := NativeColdMount.slots q p D δ ε slot j e.listed
  let job := NativeQuotedRootCalendar.job q p D δ ε slot (routing j e.listed) j e.listed
  let roads := (fun a b => (routing j e.listed a b).leg)
  let reserve := NativePhysicalReserveTable.reserve roads j.original.tree j.original.location.handle
  let oldJob := NativeCappedMemoryForest.task q p D δ ε slot j e.listed reserve
  let points := NativeCappedMemory.anchors q p D
  let rows := NativeCopiedReceipts.compiled (L)
  let family := NativeSoftBodyBusiness.atSite loc rows (NativeSoftBodyMemory.bank q p D δ ε slot)
    (NativeSoftBodyMemory.owner (NativeRoles.table (NativeGroupedSolve.geometry q p)))
  let fit := NativeQuotedMemoryService.payment q p D δ ε slot (routing j e.listed) j e.listed
  have initial := NativeCappedStart.initial q p D δ ε slot j e.listed dist metric reserve e.before honest
  have same := NativeCappedStart.phase q p D δ ε slot j e.listed dist metric
  have calibration : NativeCappedMetricExecution.Calibration (pts:=points) slots loc rows M q.source := by
    refine ⟨metric,NativeCopiedRows.typed _ _ _ _ dist metric,NativeCappedStart.registered q p D δ ε slot j e.listed,?_,?_⟩
    · intro x a found
      obtain ⟨y,named,_⟩ := NativeCappedStart.placed q p D δ ε slot j e.listed x a found
      exact same a y named
    · intro x a named
      exact same a (NativeRetimePayment.backward fit x) named
  obtain ⟨shape⟩ := NativeQuotedRootRecords.shaped q p D δ ε slot (routing j e.listed) j e.listed
  obtain ⟨layout,matches_⟩ := NativeQuotedRootCalendar.ranges q p D δ ε slot (routing j e.listed) j e.listed
  have seed : NativeCappedMetricCache.Seed (points.time dist) loc.handle (job.opening e.before) := by
    obtain ⟨a,⟨x,_,named⟩,early⟩ := NativeCappedRoots.seed q p D δ ε slot j e.listed reserve e.before
    obtain ⟨y,found,_⟩ := NativeCappedStart.placed q p D δ ε slot j e.listed x a named
    refine ⟨a,⟨NativeRetimePayment.forward fit y,?_⟩,?_⟩
    · change j.original.location.handle (NativeRetimePayment.backward fit (NativeRetimePayment.forward fit y))=some a
      rw [NativeRetimePayment.inverse]
      exact found
    · have price := initial.2 a
      rw [same a y found] at price
      exact price.trans_eq early
  have cover : NativeCappedMetricCache.Cover (points.time dist) loc.handle (job.cap e.before).endpoint := by
    rintro a ⟨x,named⟩
    have val := initial.2 a
    rw [same a (NativeRetimePayment.backward fit x) named] at val
    exact val.trans (oldJob.initial_key_inside e.before (NativeRetimePayment.backward fit x) a named).2
  have observed := NativeCappedMemoryPrices.licensed slots code.leaders job rows M q.source calibration family (fun _ => rfl)
    code.program e.before shape layout (NativeQuotedMetricProgram.actual q p D δ ε slot (routing j e.listed) j e.listed) matches_ seed cover initial
  rw [e.executed]
  exact observed

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot routing)}
theorem trace (tr : NativeCappedRootAgenda.Trace (spec q p D δ ε slot routing) (L).seeds js start log final_) (initial : Truth start) :
    Truth final_ ∧ ∀e∈log,Truth e.before := by
  induction tr with
  | nil => exact ⟨initial,fun _ no => by cases no⟩
  | skip _ _ _ ih => exact ih initial
  | step e _ ih =>
    obtain ⟨finalPrice,beforePrice⟩ := ih (entry dist metric e initial).1
    refine ⟨finalPrice,?_⟩
    intro x occurs
    rcases List.mem_cons.mp occurs with rfl|mem
    · exact initial
    · exact beforePrice _ mem

theorem priced (compare : DecidableLE ℝ) :
    let actual := run q p D δ ε slot routing compare
    Truth actual.book ∧ ∀e∈actual.opened, Truth e.before := by
  intro actual
  apply trace dist metric actual.trace
  exact ⟨⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,fun _ no => by cases no⟩,fun _ no => by cases no⟩

theorem Seen.lower {a : Handle q D} {compare : DecidableLE ℝ} (x : Seen q p D δ ε slot routing compare a) :
    (M).baseline x.sample.reading.event.address ≤ x.sample.reading.event.key :=
  (priced (δ:=δ) (ε:=ε) (slot:=slot) dist metric compare).1.2 _ x.logged.event

end UndirectedSSSP.NativeQuotedPrices
