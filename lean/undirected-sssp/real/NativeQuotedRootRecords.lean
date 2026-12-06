import NativeQuotedMemoryService
import NativeNormalizedMemoryRun
import NativeSoftBodyRecords
import NativeRetimeProjection

/-! Explicit per-job certified route quotes.

 A real normalized root exhausts exactly its named old callbacks.
Expose its completed physical state and all actual observations on the
pre-existing address type without changing the admitted cuts. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeQuotedRootRecords
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
open NativeCappedShape (Shape Own)
open NativeQuotedMemoryService (compile tree location payment execute visitor)
open NativeSoftBodyBusiness (atSite)
open MarkTree (Site)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (quoted : ∀a b : Handle q D, NativeCertificateRouter.Quote
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q p)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "rows" => NativeCopiedReceipts.compiled (L)
local notation "bank" => NativeSoftBodyMemory.bank q p D δ ε slot
local notation "owner" => NativeSoftBodyMemory.owner (T)
local notation "slots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "fit" => payment q p D δ ε slot quoted j listed
local notation "τ" => tree q p D δ ε slot quoted j listed
local notation "loc" => location q p D δ ε slot quoted j listed
local notation "code" => compile q p D δ ε slot quoted j listed
local notation "roads" => (fun a b => (quoted a b).leg)
local notation "rad" => NativePhysicalReserveTable.reserve (roads) j.original.tree j.original.location.handle
local notation "spare" => NativePhysicalReserveTable.spare (roads) j.original.tree j.original.location.handle
local notation "task" => NativeCappedMemoryForest.task q p D δ ε slot j listed (rad)

theorem numbered : NativeCappedOwnedRanks.Numbered (NativeColdGeometry.read (slots).names) 0 (loc).handle := by
  intro x
  let y := NativeRetimePayment.backward (fit) x
  have order := (NativeRetimePayment.ordinal (fit) y).symm
  rw [show NativeRetimePayment.forward (fit) y=x from NativeRetimePayment.onto (fit) x] at order
  change j.original.location.handle y=NativeColdGeometry.read (NativeColdLeaves.names j.original.tree j.original.location.handle) (0+OrderedCuts.rank x)
  rw [Nat.zero_add,←order]
  exact (NativeColdGeometry.physical _ _ y).symm

theorem shaped : Nonempty (Shape (slots) (code).leaders (code).depth (code).program (loc).handle) := by
  let widths := NativeQuotedMemoryService.widths q p D δ ε slot quoted j listed
  have count := NativeRetimePayment.size (fit)
  obtain ⟨found,read,works⟩ := NativeCappedCompiledShape.build (slots) (L).source (spare) (roads) (rad)
    (NativePhysicalReserveTable.nonnegative (roads) _ _) (τ) widths (count.le.trans (Nat.le_of_lt Nat.lt_log2_self)) (loc).handle (numbered q p D δ ε slot quoted j listed)
  have eq : found=(code) := Option.some.inj (read.symm.trans (Option.some_get _).symm)
  exact eq ▸ works

theorem records (before : ClosedPhysicalRoot.Book H H) (sound : PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site before.physical) :
    let out := (execute q p D δ ε slot quoted j listed before).1
    NativeSoftBodyArchive.Law (loc) (atSite (loc) (rows) (bank) (owner)) q.source before.next (NativeColdPhysical.physical out) ∧
      ∀a,Own (loc).handle a → a∈out.samples.map NativePhysicalCalendar.Sample.handle := by
  let st := NativeColdPhysical.mount (slots) (NativePhysicalCalendar.initial (tree:=(τ)) before ((task).quote before) ((task).opening before))
  have initial := NativeSoftBodyArchive.initial (loc) (atSite (loc) (rows) (bank) (owner)) q.source before ((task).quote before) ((task).opening before) sound
  have archive := NativeSoftBodyArchive.run (loc) (atSite (loc) (rows) (bank) (owner)) q.source before.next (slots) (code).leaders (code).program
    ((task).opening before) ((task).cap before) st initial
  obtain ⟨shape⟩ := shaped q p D δ ε slot quoted j listed
  obtain ⟨a,has⟩ := ArchiveRoot.occupied (task).handles
  obtain ⟨lo,hi⟩ := ArchiveRoot.inside (task).handles ((task).quote before) a has
  have all := NativeCappedExhaustion.root (slots) (code).leaders (visitor q p D δ ε slot quoted j listed) (loc).handle
    (NativeSoftBodyBusiness.roster (slots) (loc) (rows) (bank) (owner)) (code).program shape _ _ (lo.trans hi) st (fun _ _ => rfl)
  exact ⟨archive,fun a owned => (archive.marked a).mp (all.2 a owned)⟩

def run (before : ClosedPhysicalRoot.Book H H) :=
  NativeRetimeProjection.state (fit) (execute q p D δ ε slot quoted j listed before).1

theorem actual (before : ClosedPhysicalRoot.Book H H) (sound : PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site before.physical) :
    let out := run q p D δ ε slot quoted j listed before
    NativeSoftBodyArchive.Law j.original.location (NativeSoftBodyRecords.selected q p D δ ε slot j) q.source before.next
      (NativeColdPhysical.physical out) ∧ ∀a,Own j.original.location.handle a → a∈out.samples.map NativePhysicalCalendar.Sample.handle := by
  let output := (execute q p D δ ε slot quoted j listed before).1
  obtain ⟨kept,all⟩ := records q p D δ ε slot quoted j listed before sound
  intro projected
  have hs := NativeRetimeProjection.callbacks (fit) output
  refine ⟨⟨kept.sound,?_,?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := (NativeRetimeProjection.member (fit) output x).mp hx
    exact NativeRetimeProjection.logged (fit) j.original.location _ r (kept.logged r hr)
  · simpa only [projected,run,NativeRetimeProjection.state,NativeColdPhysical.physical,NativePhysicalCalendar.State.book,List.length_map] using kept.count
  · simpa only [projected,run,NativeRetimeProjection.state,NativeColdPhysical.physical,NativeSoftBodyArchive.events,List.map_map,Function.comp_def,
      NativeRetimeProjection.sample,NativeRetimeProjection.reading] using kept.serial
  · change ((NativeRetimeProjection.state (fit) output).samples.map NativePhysicalCalendar.Sample.handle).Nodup
    rw [hs];exact kept.unique
  · intro a
    change output.store.machine.finished a=true ↔ a∈(NativeRetimeProjection.state (fit) output).samples.map NativePhysicalCalendar.Sample.handle
    rw [hs];exact kept.marked a
  · rintro a ⟨x,hx⟩
    change a∈(NativeRetimeProjection.state (fit) output).samples.map NativePhysicalCalendar.Sample.handle
    rw [hs]
    exact all a ⟨NativeRetimePayment.forward (fit) x,by change j.original.location.handle (NativeRetimePayment.backward _ (NativeRetimePayment.forward _ _))=_;rw [NativeRetimePayment.inverse];exact hx⟩

end UndirectedSSSP.NativeQuotedRootRecords
