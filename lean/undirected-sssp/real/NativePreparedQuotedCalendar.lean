import NativePreparedQuotedStart
import NativePreparedQuotedRecords
import NativeSoftBodyCalendar
/-! Explicit per-job certified route quotes.

 The normalized kernel uses the same opening and cap as the
registered job. Its real temporal ranges give both addressed receipts
and the two-sided chronology of its actual tagged cuts. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativePreparedQuotedCalendar
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
open NativePreparedQuotedService (compile tree location payment execute visitor widths)
open NativeSoftBodyBusiness (atSite)
open MarkTree (Site)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (quoted : ∀a b : Handle q D, NativeCertificateRouter.Quote
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativePreparedQuotedLayout.raw q p D cfg).jobs)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "bank" => NativePreparedQuotedLayout.bank q p D cfg
local notation "owner" => NativeSoftBodyMemory.owner (NativeRoles.table (NativeGroupedSolve.geometry q p))
local notation "slots" => NativePreparedQuotedLayout.slots q p D cfg j listed
local notation "fit" => payment q p D cfg quoted j listed
local notation "τ" => tree q p D cfg quoted j listed
local notation "loc" => location q p D cfg quoted j listed
local notation "code" => compile q p D cfg quoted j listed
local notation "w" => widths q p D cfg quoted j listed
local notation "roads" => (fun a b => (quoted a b).leg)
local notation "rad" => NativePhysicalReserveTable.reserve (roads) j.original.tree j.original.location.handle
local notation "spare" => NativePhysicalReserveTable.spare (roads) j.original.tree j.original.location.handle
local notation "task" => NativePreparedQuotedLayout.task q p D cfg j listed (rad)
local notation "family" => atSite (loc) (rows) (bank) (owner)
local notation "vis" => visitor q p D cfg quoted j listed

def job : NativeRootForest.Job H H where
  tree := τ
  location := loc
  handles := (task).handles
  owns := fun x => (task).owns (NativeRetimePayment.backward (fit) x)
  force := (task).force
  layout := fun _ => CompleteNativeGrid.uniform 0 ⟨0,true⟩ (fun _ => ⟨fun _ => none,fun _ b => b⟩) (τ) (w)

theorem inverse (x : Site (τ)) (a : H) (found : (loc).handle x=some a) : (loc).address a=x := by
  have old := NativePreparedQuotedLayout.inverse q p D cfg j listed (NativeRetimePayment.backward (fit) x) a found
  exact (congrArg (NativeRetimePayment.forward (fit)) old).trans (NativeRetimePayment.onto (fit) x)

theorem ranges :
    NativeCappedTemporalLayout.Layout (slots) (code).depth (code).program (loc).handle ∧
      NativeCappedProgramRanges.Matches (code).depth (code).program (NativeColdBuild.full _) := by
  let packets := NativePreparedQuotedService.packets q p D cfg quoted j listed
  have made : NativeColdBuild.build packets (rad) (slots).names (τ) (w)=some (code) := (Option.some_get _).symm
  have count := NativeRetimePayment.size (fit)
  refine ⟨NativeCappedMemoryLayout.build (slots) (L).source (spare) (roads) (rad) (NativePhysicalReserveTable.nonnegative (roads) _ _)
    (τ) (w) (count.le.trans (Nat.le_of_lt Nat.lt_log2_self)) (loc).handle (NativePreparedQuotedRecords.numbered q p D cfg quoted j listed) ?_ (code) made,
    NativeCappedProgramRanges.build packets (rad) (slots).names (τ) (w) made⟩
  intro i a named
  rw [count]
  by_contra absent
  have no := NativeColdLeaves.virtual j.original.tree j.original.location.handle i (Nat.le_of_not_gt absent)
  have impossible := named.symm.trans no
  contradiction

theorem timely (before : ClosedPhysicalRoot.Book H H) :
    let out := (execute q p D cfg quoted j listed before).1
    NativeCappedTimelyReceipt.History (loc) ((task).opening before) (NativeColdPhysical.physical out) := by
  obtain ⟨shape⟩ := NativePreparedQuotedRecords.shaped q p D cfg quoted j listed
  obtain ⟨layout,matches_⟩ := ranges q p D cfg quoted j listed
  have inj : Function.Injective (fun a => (j.original.location.ports.template a).address) := by
    intro a b eq
    change (j.original.location.ports.template a).address=(j.original.location.ports.template b).address at eq
    rw [(L).templates j listed a,(L).templates j listed b] at eq
    exact NativeCopiedRows.Copy.index_injective (Fin.ext eq)
  let business := NativeSoftBodyBusiness.business (slots) (loc) (rows) (bank) (owner) ((task).opening before)
    (NativePreparedQuotedStart.registered q p D cfg j listed) inj (inverse q p D cfg quoted j listed)
  exact NativeCappedMemoryDeadlines.kernel (slots) (code).leaders (job q p D cfg quoted j listed) (vis) before business
    (code).program shape layout matches_

theorem cuts (before : ClosedPhysicalRoot.Book H H) :
    let out := (execute q p D cfg quoted j listed before).1
    NativeCappedCutSpans.Span (NativeCappedCutSpans.Window ⟨id,id⟩ ((task).opening before) ((task).cap before)) [] out.samples := by
  obtain ⟨shape⟩ := NativePreparedQuotedRecords.shaped q p D cfg quoted j listed
  let task_ := job q p D cfg quoted j listed
  let start := NativeColdPhysical.mount (slots) (task_.initial before)
  have fired := NativeCappedCutExecution.observed (slots) (code).leaders (vis) (by
    intro t term win path s
    cases term with
    | quiet => exact NativeCappedCutSpans.idle _ _
    | leaf b => exact NativeCappedCutExecution.terminal (slots) (loc) ((family) (path.embed (.vertex b))) (.leaf b) win path s)
    (code).depth (code).program (loc).handle shape (ranges q p D cfg quoted j listed).1 ⟨none,.root (task_.opening before) (task_.cap before)⟩
    ⟨id,id⟩ NativeCappedCutSpans.root_path _ (NativeCappedCutExecution.first (code).depth (code).program (task_.opening before)) start
  exact fired.1

end UndirectedSSSP.NativePreparedQuotedCalendar
