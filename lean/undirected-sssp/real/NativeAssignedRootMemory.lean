import NativeAssignedHostLedger
import NativeQuotedProbeBound
import NativeSoftBodySlotPreparation

/-! Mount the root program bought by the actual assigned/promoted itinerary
on its source-seeded register rows and its own retimed callback slots. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedRootMemory
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity Handle)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeAssignedMixedRouting (quotes metric)
open NativePhysicalReserveTable (spare reserve)
open NativeMixedFrameBoundaries (bridges packets packetCost)
open NativeSoftBodyPacketSites (Packet)
open NativeAdjacentAllowance (bill)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "frame" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "rosterProgram" => NativeAssignedCalibratedJobs.program out eps C cp δ η
local notation "source" => (rosterProgram).source
local notation "offers" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "qts" => quotes Y T source base offers
local notation "dist" => metric Y T source base offers
local notation "fare" => fun a b => (adjacent base (buckets offers) a b).amount
variable (i : Fin f.roots.size)
local notation "size" => (Y).trees i.val
local notation "names" => label i
local notation "paid" => fun a b => (qts i a b).amount
local notation "roads" => fun a b => (qts i a b).leg
local notation "positive" => (Y).widths i

local notation "H" => Handle q D
local notation "shape" => NativeAssignedMixedProgram.hierarchy out eps C cp δ η i
local notation "newTree" => NativeRetimePayment.tree 2 (by decide) (NativeAdjacentRetime.metric paid size positive names)
local notation "widths" => NativeAdjacentPhysicalPlan.widths paid size positive shape names
local notation "rad" => reserve roads size names
local notation "extra" => spare roads size names
local notation "code" => NativeAssignedPhysicalOffers.compile out eps C cp δ η i
local notation "oldBank" => NativeFiberJobs.bank Y T i
local notation "fit" => NativeAdjacentPhysicalPlan.payment paid size positive shape names
local notation "rows" => NativeCopiedReceipts.compiled rosterProgram
local notation "owner" => NativeSoftBodyMemory.owner T
local notation "bank" => NativeSoftBodyBusiness.build rows owner
open MarkTree (Site)
open NativePhysicalCalendar (Addressing)
open NativeRetimePayment (forward backward)
open NativeCappedTimelyReceipt (History)
open NativeCappedRecursiveCredit (budget balance)
open NativeCappedCallDebit (pending)
open ClosedPhysicalRoot (Book)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def original : Addressing H H size :=
  ⟨NativeCopiedRows.ports T (NativeFiberJobs.placement Y) source i.val (Y).bottom,names,NativeFiberJobs.address Y i.val⟩
local notation "prior" => original out eps C cp δ η i

def slots := NativeColdLeaves.handles size prior (NativeFiberJobs.inverse Y T i)
local notation "table" => slots out eps C cp δ η i

def machine := NativeSoftBodySlotPreparation.machine source roads extra rad (table).names newTree widths
  ((NativeRetimePayment.size fit).le.trans (Nat.le_of_lt Nat.lt_log2_self))

theorem compiled : (machine out eps C cp δ η i).code=code := by
  have built := NativeSoftBodySlotPreparation.machine_code source roads extra rad (table).names newTree widths
    ((NativeRetimePayment.size fit).le.trans (Nat.le_of_lt Nat.lt_log2_self))
  exact Option.some.inj (built.symm.trans (Option.some_get _).symm)

def location : Addressing H H newTree :=
  ⟨(prior).ports,names ∘ backward fit,forward fit ∘ (prior).address⟩
local notation "loc" => location out eps C cp δ η i
local notation "visits" => NativeSoftBodyBusiness.atSite loc rows bank owner
local notation "visitor" => NativeObservedWaitingExecution.visitor table loc visits

theorem inverse (x : Site newTree) (a : H) (found : (loc).handle x=some a) : (loc).address a=x :=
  (congrArg (forward fit) (NativeFiberJobs.inverse Y T i (backward fit x) a found)).trans (NativeRetimePayment.onto fit x)

theorem numbered : NativeCappedOwnedRanks.Numbered (NativeColdGeometry.read (table).names) 0 (loc).handle := by
  intro x
  let y := backward fit x
  have atY := (NativeRetimePayment.ordinal fit y).symm
  rw [show forward fit y=x from NativeRetimePayment.onto fit x] at atY
  change names y=NativeColdGeometry.read (NativeColdLeaves.names size names) (0+OrderedCuts.rank x)
  rw [Nat.zero_add,←atY]
  exact (NativeColdGeometry.physical _ _ y).symm

private theorem shaped : Nonempty (NativeCappedShape.Shape table (code).leaders (code).depth (code).program (loc).handle) := by
  have count := NativeRetimePayment.size fit
  obtain ⟨found,read,works⟩ := NativeCappedCompiledShape.build table source extra roads rad
    (NativePhysicalReserveTable.nonnegative roads _ _) newTree widths (count.le.trans (Nat.le_of_lt Nat.lt_log2_self))
    (loc).handle (numbered out eps C cp δ η i)
  have eq : found=code := Option.some.inj (read.symm.trans (Option.some_get _).symm)
  exact eq ▸ works

private theorem ranges : NativeCappedTemporalLayout.Layout table (code).depth (code).program (loc).handle ∧
    NativeCappedProgramRanges.Matches (code).depth (code).program (NativeColdBuild.full _) := by
  let stores := NativeCappedPrepared.packets source extra roads rad (table).names newTree widths
  have made : NativeColdBuild.build stores rad (table).names newTree widths=some code := (Option.some_get _).symm
  have count := NativeRetimePayment.size fit
  refine ⟨NativeCappedMemoryLayout.build table source extra roads rad (NativePhysicalReserveTable.nonnegative roads _ _)
    newTree widths (count.le.trans (Nat.le_of_lt Nat.lt_log2_self)) (loc).handle (numbered out eps C cp δ η i) ?_ code made,
    NativeCappedProgramRanges.build stores rad (table).names newTree widths made⟩
  intro j a found
  rw [count]
  by_contra none
  have no := NativeColdLeaves.virtual size names j (Nat.le_of_not_gt none)
  have impossible := found.symm.trans no
  contradiction

def job (sites : WindowExhaustion.Sites H) (found : oldBank=some sites) : NativeRootForest.Job H H where
  tree := newTree
  location := loc
  handles := sites
  owns := by
    intro x a seen
    obtain ⟨other,eq,owns⟩ := (NativeFiberJobs.roster_iff size names a).mpr ⟨backward fit x,seen⟩
    exact Option.some.inj (eq.symm.trans found) ▸ owns
  force := fun _ a => NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q P)
    (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q P)) a.role
  layout := fun _ => CompleteNativeGrid.uniform 0 ⟨0,true⟩ (fun _ => ⟨fun _ => none,fun _ b => b⟩) newTree widths


private theorem registered : NativePrices.Registered (loc).ports rows := by
  intro batch present row belongs y target _
  obtain ⟨a,rfl⟩ := NativeCopiedRows.targets_actual _ _ _ _ batch present row belongs y target
  change (NativeCopiedRows.fire _ _ (NativeCopiedRows.Copy.decode source a.index)).address=a.index.val
  rw [NativeCopiedRows.Copy.decode_index];rfl

def execute (sites : WindowExhaustion.Sites H) (real : oldBank=some sites) (before : Book H H) := NativeCappedKernel.begin table (code).leaders visitor (code).program
  ((job out eps C cp δ η i sites real).opening before) ((job out eps C cp δ η i sites real).cap before) (NativeColdPhysical.mount table ((job out eps C cp δ η i sites real).initial before))

theorem archive (sites : WindowExhaustion.Sites H) (real : oldBank=some sites) (before : Book H H)
    (valid : PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site before.physical) :
    NativeSoftBodyArchive.Law loc visits q.source before.next
      (NativeColdPhysical.physical (execute out eps C cp δ η i sites real before).1) := by
  let task := job out eps C cp δ η i sites real
  let start := NativeColdPhysical.mount table (task.initial before)
  have initial := NativeSoftBodyArchive.initial loc visits q.source before (task.quote before) (task.opening before) valid
  exact NativeSoftBodyArchive.run loc visits q.source before.next table (code).leaders (code).program
    (task.opening before) (task.cap before) start initial

local notation "addresses" => NativeCopiedForest.rootTable source (rosterProgram).placement

theorem segment (sites : WindowExhaustion.Sites H) (real : oldBank=some sites) (before : Book H H) :
    let book := (execute out eps C cp δ η i sites real before).1.store.machine.body
    NativePatchedForest.Segment addresses before book ∧ GraphActivation.RootOrigin i.val before book := by
  let task := job out eps C cp δ η i sites real
  let start := NativeColdPhysical.mount table (task.initial before)
  have reg := NativeCopiedForest.registered (HardeningPipeline.edges q.numerical) source T (P).guard
    (rosterProgram).placement (rosterProgram).permits
  apply NativeCappedObservedTransactions.run table (code).leaders loc visits
    (fun b _ _ => NativePatchedForest.Segment addresses before b ∧ GraphActivation.RootOrigin i.val before b)
    _ _ (code).program _ _ _ start
    ⟨NativePatchedForest.Segment.start ..,GraphActivation.Extension.refl _,fun _ preceding => .inl preceding⟩
  intro x a _ cuts z st _ old
  dsimp only
  rw [NativePhysicalCalendar.act_book]
  exact NativeCappedBookExecution.transaction loc (visits x) addresses reg before st.book old _ a z

def failed (sites : WindowExhaustion.Sites H) (real : oldBank=some sites) (before : Book H H) : Nat := NativeObservedRecursiveProbes.failed table (code).leaders loc visits (code).depth (code).program
    ⟨none,.root ((job out eps C cp δ η i sites real).opening before) ((job out eps C cp δ η i sites real).cap before)⟩ ⟨id,id⟩
    (NativeColdProgram.fresh (code).depth (code).program ((job out eps C cp δ η i sites real).opening before))
    (NativeColdPhysical.mount table ((job out eps C cp δ η i sites real).initial before))

theorem credit_nonneg : 0≤budget (code).depth (code).program := by
  obtain ⟨certificate⟩ := shaped out eps C cp δ η i
  exact NativeCappedCreditBounds.unopened table (code).leaders _ _ _ certificate

/-- Every failed probe counted in the actual body-selected recursive run at
this occupied root is paid by this very assigned/mixed compiled program. -/
theorem root (sites : WindowExhaustion.Sites H) (real : oldBank=some sites) (before : Book H H) : (failed out eps C cp δ η i sites real before:ℝ)≤budget (code).depth (code).program := by
  let task := job out eps C cp δ η i sites real
  let start := NativeColdPhysical.mount table (task.initial before)
  let visit := visitor
  let P_ := fun (st : NativeColdPhysical.State H H newTree (NativeColdLeaves.width size)) =>
    History loc (task.opening before) (NativeColdPhysical.physical st)
  have inj : Function.Injective (fun a => ((loc).ports.template a).address) := by
    intro a b eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  have law : NativeCappedFrontierDispatch.Business table (loc).handle (loc).address visit P_ :=
    NativeSoftBodyBusiness.business table loc rows bank owner (task.opening before)
      (registered out eps C cp δ η i) inj (inverse out eps C cp δ η i)
  obtain ⟨matched⟩ := shaped out eps C cp δ η i
  obtain ⟨spanLayout,matches_⟩ := ranges out eps C cp δ η i
  have normal := NativeAssignedPhysicalOffers.normal out eps C cp δ η i
  obtain ⟨a,member⟩ := ArchiveRoot.occupied task.handles
  have bounds := ArchiveRoot.inside task.handles (task.quote before) a member
  have inside : NativeSchedule.Contains (task.opening before) (task.cap before) (task.opening before) := ⟨le_rfl,bounds.1.trans bounds.2⟩
  have initialState := NativeColdPhysical.first table (task.initial before)
  have fences := NativeCappedFenceCache.initial (code).depth (code).program (NativeColdBuild.full _) matches_
    (task.opening before) (NativeCappedRoots.whole _)
  have initial : P_ start := ⟨NativeCappedOfferBook.initial task before,(fun _ no => by cases no),(fun _ no => by cases no)⟩
  have debits := NativeObservedProbeInduction.run table (code).leaders (loc) visits P_ law (task.opening before)
    (fun _ old a => (old.pending.1 a).le) (code).depth (code).program (NativeColdBuild.full _) (loc).handle matched spanLayout matches_
    ⟨none,.root (task.opening before) (task.cap before)⟩ (task.opening before)
    (show NativeCappedNormalizedCursor.Registered (task.opening before) (.root (task.opening before) (task.cap before)) from le_rfl)
    normal ⟨id,id⟩ (fun _ => rfl) (fun _ _ => rfl) (NativeColdProgram.fresh (code).depth (code).program (task.opening before)) start
    (fun _ => False) initialState.2 fences inside.2 (.inl ⟨_,rfl,inside,fun _ _ => rfl⟩)
    (fun a ⟨x,named⟩ _ => (task.initial_key_inside before x a named).1) initial le_rfl
  change (failed out eps C cp δ η i sites real before:ℝ)+_≤_ at debits
  have charged := debits.trans_eq (NativeCappedRecursiveCredit.initial table (code).leaders (code).depth (code).program
    (loc).handle matched (task.opening before) start)
  let result := NativeCappedKernel.begin table (code).leaders visit (code).program (task.opening before) (task.cap before) start
  have nonnegative : 0≤pending (balance table (code).leaders (code).depth (code).program (loc).handle matched) result.2 result.1 := by
    cases kept : result.2 with
    | none => simp [pending]
    | some saved =>
      simpa only [pending,kept,Option.map_some,Option.getD_some] using
        NativeCappedCreditBounds.live table (code).leaders _ _ _ matched saved result.1
  exact (le_add_of_nonneg_right nonnegative).trans charged

end UndirectedSSSP.NativeAssignedRootMemory
