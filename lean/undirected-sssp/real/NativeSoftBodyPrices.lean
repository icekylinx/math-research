import NativeSoftBodyObservations
import NativeCappedMemoryPrices
/-! Every opened capped root inherits the metric correctness of the
previous archive. Induction starts at the source copy's empty book,
so observations in the final execution have genuine role-price lower
bounds without any priced-input assumption. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeSoftBodyPrices
open scoped NNReal
open NativeSoftBodyEntries (Entry)
open NativeSoftBodyObservations (Seen)
open NativeSoftBodyIndexedRoots (spec run)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open OriginalOutput (IsDistance)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "E" => Entry q p D δ ε slot
variable (dist : Fin q.addresses.size → ℝ≥0)
  (metric : ∀v, IsDistance (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source v (dist v))
local notation "M" => NativeCopiedRows.baselines (NativeGroupedSolve.geometry q p) dist metric (2*capacity q D)
local notation "Truth" => NativePrices.BookOK M G q.source Copy.site

theorem entry (e : E) (honest : Truth e.before) :
    NativeRolePrices.Priced (g:=G) (src:=q.source) (point:=Copy.site) M e.job.original.location (NativeColdPhysical.physical e.state) := by
  have applied := NativeCappedMemoryPrices.observed q p D δ ε slot dist metric e.job e.listed e.before (NativeSoftBodyRecords.selected q p D δ ε slot e.job) (fun _ => rfl) honest
  dsimp only at applied
  rw [e.executed]
  exact applied

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot)}
theorem trace (tr : NativeCappedRootAgenda.Trace (spec q p D δ ε slot) (L).seeds js start log final_) (initial : Truth start) :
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
    let actual := run q p D δ ε slot compare
    Truth actual.book ∧ ∀e∈actual.opened, Truth e.before := by
  intro actual
  apply trace dist metric actual.trace
  exact ⟨⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,fun _ no => by cases no⟩,fun _ no => by cases no⟩

theorem Seen.lower {a : Handle q D} {compare : DecidableLE ℝ} (x : Seen q p D δ ε slot compare a) :
    (M).baseline x.sample.reading.event.address ≤ x.sample.reading.event.key :=
  (priced (δ:=δ) (ε:=ε) (slot:=slot) dist metric compare).1.2 _ x.logged.event

end UndirectedSSSP.NativeSoftBodyPrices
