import NativeObservedProbeInduction
import NativeRetimeRootCalendar

/-! All recursive failures of the actual normalized body-selected root
are paid by that very compiled program's finite income account. The
actual grafted specialization supplies normalization internally. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeRetimeProbeBound
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest capacity Handle)
open NativeColdProgram (fresh)
open NativeColdPhysical (physical)
open NativeCappedTimelyReceipt (History)
open NativeSoftBodyMemory (bank owner)
open NativeCappedRecursiveCredit (budget balance)
open NativeCappedCallDebit (pending)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "loc" => NativeRetimeMemoryService.location q p D δ ε slot j listed
local notation "code" => NativeRetimeMemoryService.compile q p D δ ε slot j listed
local notation "job" => NativeRetimeRootCalendar.job q p D δ ε slot j listed
local notation "slots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "family" => NativeSoftBodyBusiness.atSite (loc) (rows) (bank q p D δ ε slot) (owner (NativeRoles.table (geometry q p)))

def failed (before : Book H H) : Nat :=
  NativeObservedRecursiveProbes.failed (slots) (code).leaders (loc) (family) (code).depth (code).program
    ⟨none,.root ((job).opening before) ((job).cap before)⟩ ⟨id,id⟩
    (fresh (code).depth (code).program ((job).opening before)) (NativeColdPhysical.mount (slots) ((job).initial before))

theorem root (before : Book H H) (normal : NativeCappedGridResidency.Normal (code).depth (code).program none) :
    (failed q p D δ ε slot j listed before:ℝ)≤budget (code).depth (code).program := by
  let start : NativeColdPhysical.State H H (NativeRetimeMemoryService.tree q p D δ ε slot j listed) (NativeColdLeaves.width j.original.tree) :=
    NativeColdPhysical.mount (slots) (NativePhysicalCalendar.initial before ((job).quote before) ((job).opening before))
  let visit := NativeObservedWaitingExecution.visitor (slots) (loc) (family)
  let P_ := fun (s : NativeColdPhysical.State H H (NativeRetimeMemoryService.tree q p D δ ε slot j listed) (NativeColdLeaves.width j.original.tree)) => History (loc) ((job).opening before) (physical s)
  have inj : Function.Injective (fun a => ((loc).ports.template a).address) := by
    intro a b eq
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  have law : NativeCappedFrontierDispatch.Business (slots) (loc).handle (loc).address visit P_ :=
    NativeSoftBodyBusiness.business (slots) (loc) (rows) (bank q p D δ ε slot) (owner (NativeRoles.table (geometry q p)))
      ((job).opening before) (NativeCappedStart.registered q p D δ ε slot j listed) inj (NativeRetimeRootCalendar.inverse q p D δ ε slot j listed)
  obtain ⟨shape⟩ := NativeRetimeRootRecords.shaped q p D δ ε slot j listed
  obtain ⟨layout,matches_⟩ := NativeRetimeRootCalendar.ranges q p D δ ε slot j listed
  obtain ⟨a,member⟩ := ArchiveRoot.occupied (job).handles
  have bounds := ArchiveRoot.inside (job).handles ((job).quote before) a member
  have inside : NativeSchedule.Contains ((job).opening before) ((job).cap before) ((job).opening before) := ⟨le_rfl,bounds.1.trans bounds.2⟩
  have first := NativeColdPhysical.first (slots) ((job).initial before)
  have fences := NativeCappedFenceCache.initial (code).depth (code).program (NativeColdBuild.full _) matches_
    ((job).opening before) (NativeCappedRoots.whole _)
  have initial : P_ start := ⟨NativeCappedOfferBook.initial (job) before,(fun _ no => by cases no),(fun _ no => by cases no)⟩
  have paid := NativeObservedProbeInduction.run (slots) (code).leaders (loc) (family) P_ law ((job).opening before)
    (fun _ old a => (old.pending.1 a).le) (code).depth (code).program (NativeColdBuild.full _) (loc).handle shape layout matches_
    ⟨none,.root ((job).opening before) ((job).cap before)⟩ ((job).opening before)
    (show NativeCappedNormalizedCursor.Registered ((job).opening before) (.root ((job).opening before) ((job).cap before)) from le_rfl)
    normal ⟨id,id⟩ (fun _ => rfl) (fun _ _ => rfl) (fresh (code).depth (code).program ((job).opening before)) start
    (fun _ => False) first.2 fences inside.2 (.inl ⟨_,rfl,inside,fun _ _ => rfl⟩)
    (fun a ⟨x,named⟩ _ => ((job).initial_key_inside before x a named).1) initial le_rfl
  change (failed q p D δ ε slot j listed before:ℝ)+_≤_ at paid
  have charged := paid.trans_eq (NativeCappedRecursiveCredit.initial (slots) (code).leaders (code).depth (code).program
    (loc).handle shape ((job).opening before) start)
  let out := NativeCappedKernel.begin (slots) (code).leaders visit (code).program ((job).opening before) ((job).cap before) start
  have nonnegative : 0≤pending (balance (slots) (code).leaders (code).depth (code).program (loc).handle shape) out.2 out.1 := by
    cases kept : out.2 with
    | none => simp [pending,kept]
    | some saved =>
      simpa only [pending,kept,Option.map_some,Option.getD_some] using
        NativeCappedCreditBounds.live (slots) (code).leaders _ _ _ shape saved out.1
  exact (le_add_of_nonneg_right nonnegative).trans charged

theorem actual (q : mask.Quotient) (limit : Nat) (η : ℝ≥0) (positive : 0<η) (δ ε : ℝ)
    (slot : Fin (capacity q (NativeMemoryGraft.run q limit η positive)))
    (j : NativeCopiedForest.Job q.addresses.size (2*capacity q (NativeMemoryGraft.run q limit η positive))
      (NativeMemoryGraft.run q limit η positive).count)
    (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size)
      (NativeMemoryGraft.run q limit η positive) δ ε slot).jobs)
    (before : Book (Handle q (NativeMemoryGraft.run q limit η positive)) (Handle q (NativeMemoryGraft.run q limit η positive))) :
    (failed q (NativeRadialCompiler.parameters q.addresses.size) (NativeMemoryGraft.run q limit η positive) δ ε slot j listed before:ℝ)≤
      budget (NativeRetimeMemoryService.compile q (NativeRadialCompiler.parameters q.addresses.size)
        (NativeMemoryGraft.run q limit η positive) δ ε slot j listed).depth
        (NativeRetimeMemoryService.compile q (NativeRadialCompiler.parameters q.addresses.size)
        (NativeMemoryGraft.run q limit η positive) δ ε slot j listed).program :=
  root q _ _ δ ε slot j listed before (NativeNormalizedMemoryRun.actual q limit η positive δ ε slot j listed)

end UndirectedSSSP.NativeRetimeProbeBound
