import NativeQuotedRouting
import NativeQuotedPassiveRun
import NativeQuotedForce
import NativeCappedSourceBank

/-! Correctness with independently prepared certified root itineraries.

 Source protection on the observer-scoped physical forest. Every
actual root and every selected-body callback preserves the initial zero
in the raw direct bank and in all archived source snapshots. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeQuotedSourceSeed
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw)
open NativePhysicalCalendar (Sample)
open NativeQuotedForestEntries (Entry)
open NativeQuotedForestAgenda (run spec)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
variable {routing : NativeQuotedRouting.Family q p D δ ε slot}
local notation "H" => Handle q D
local notation "L" => raw q p D δ ε slot
local notation "E" => Entry q p D δ ε slot routing
local notation "task" => NativeCappedMemoryForest.task q p D δ ε slot
local notation "program" => NativeMemoryPhysicalProgram.compile q p D δ ε slot

def Protected (x : H) (b : Book H H) :=
  DirectReceipts.Covers b.physical x .direct 0 ∧
    ∀r∈b.samples,DirectReceipts.Covers r.2 x .direct 0

theorem entry (e : E) (before : Protected (L).source e.before) : Protected (L).source e.after := by
  let j := e.job
  let loc := NativeQuotedMemoryService.location q p D δ ε slot (routing j e.listed) j e.listed
  let family := NativeSoftBodyBusiness.atSite loc (NativeCopiedReceipts.compiled (L))
    (NativeSoftBodyMemory.bank q p D δ ε slot) (NativeSoftBodyMemory.owner (NativeRoles.table (NativeGroupedSolve.geometry q p)))
  let slots := NativeColdMount.slots q p D δ ε slot j e.listed
  let code := NativeQuotedMemoryService.compile q p D δ ε slot (routing j e.listed) j e.listed
  let job := NativeQuotedRootCalendar.job q p D δ ε slot (routing j e.listed) j e.listed
  let start := NativeColdPhysical.mount slots (job.initial e.before)
  let inv := fun (b : Book H H) (_ : List (Sample H H job.tree)) (_ : H→Bool) => Protected (L).source b
  have commits : NativeCappedObservedTransactions.Commits loc family inv := by
    intro site a _ cuts z st _ old fire next
    let rows := family site
    let ports := loc.ports
    let cut := NativePhysicalCalendar.cutsFor loc cuts
    let snap := rows.passive (ClosedPhysicalRoot.gate ports cut) fire st.book.physical
    constructor
    · change DirectReceipts.Covers (NativePhysicalCalendar.act loc rows site a cuts fire st).book.physical (L).source .direct 0
      rw [NativePhysicalCalendar.act_book]
      exact ExteriorWrites.sends_keep fire snap (fun t => cut (ports.destination t)) rows.batches (snap,[]) (L).source .direct 0 old.1
    · intro sample present
      change sample∈(NativePhysicalCalendar.act loc rows site a cuts fire st).book.samples at present
      rw [NativePhysicalCalendar.act_book] at present
      change sample∈(fire,snap)::st.book.samples at present
      rcases List.mem_cons.mp present with rfl|earlier
      · exact old.1
      · exact old.2 _ earlier
  have fired := NativeCappedObservedTransactions.run slots code.leaders loc family inv commits _ code.program
    ⟨none,.root (job.opening e.before) (job.cap e.before)⟩ ⟨id,id⟩ (NativeColdProgram.fresh code.depth code.program (job.opening e.before)) start before
  unfold Entry.after
  rw [e.executed]
  exact fired

theorem trace {js first log last} (tr : NativeCappedRootAgenda.Trace (spec q p D δ ε slot routing) (L).seeds js first log last)
    (initial : Protected (L).source first) : Protected (L).source last := by
  induction tr with
  | nil => exact initial
  | skip _ _ _ ih => exact ih initial
  | step e _ ih => exact ih (entry e initial)

theorem actual (compare : DecidableLE ℝ) :
    let last := (run q p D δ ε slot routing compare).book
    last.physical.direct (L).source=some 0 ∧ ∀sample∈last.samples,sample.2.direct (L).source=some 0 := by
  let yes := trace (run q p D δ ε slot routing compare).trace
    (show Protected (L).source (GraphForest.initial (L).source) from
      ⟨⟨0,by simp [ExteriorWrites.slot,GraphForest.initial,PhysicalBusiness.initial,RawRetirement.write,RawRetirement.improved],le_rfl⟩,
        fun _ no => by contradiction⟩)
  have zero {b : PhysicalBusiness.Body H} (alive : DirectReceipts.Covers b (L).source .direct 0) : b.direct (L).source=some 0 := by
    obtain ⟨v,held,le⟩ := alive
    exact le_antisymm le bot_le ▸ held
  exact ⟨zero yes.1,fun sample inside => zero (yes.2 sample inside)⟩

end UndirectedSSSP.NativeQuotedSourceSeed
