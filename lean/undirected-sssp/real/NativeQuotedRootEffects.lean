import NativeQuotedRootRecords
import NativeRetimeRootEffects
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedRootEffects
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
open NativeCappedShape (Own)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
variable (quoted : ∀a b : Handle q D, NativeCertificateRouter.Quote
  (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a b)
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
  (listed : j∈(NativeMemoryRegistration.raw q p D δ ε slot).jobs)
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "owner" => NativeSoftBodyMemory.owner (NativeRoles.table (NativeGroupedSolve.geometry q p))
local notation "bank" => NativeSoftBodyMemory.bank q p D δ ε slot
local notation "loc" => NativeQuotedMemoryService.location q p D δ ε slot quoted j listed
local notation "family" => NativeSoftBodyBusiness.atSite (loc) (R) (bank) (owner)
local notation "slots" => NativeColdMount.slots q p D δ ε slot j listed
local notation "code" => NativeQuotedMemoryService.compile q p D δ ε slot quoted j listed
local notation "pay" => NativeQuotedMemoryService.payment q p D δ ε slot quoted j listed
local notation "rad" => NativePhysicalReserveTable.reserve ((fun a b => (quoted a b).leg)) j.original.tree j.original.location.handle
local notation "job" => NativeCappedMemoryForest.task q p D δ ε slot j listed (rad)
variable (before : ClosedPhysicalRoot.Book (Handle q D) (Handle q D))
local notation "initial" => NativeColdPhysical.mount (slots) (NativePhysicalCalendar.initial (tree:=NativeQuotedMemoryService.tree q p D δ ε slot quoted j listed) before ((job).quote before) ((job).opening before))
local notation "out" => NativeQuotedMemoryService.execute q p D δ ε slot quoted j listed before
local notation "projected" => NativeColdPhysical.physical (NativeQuotedRootRecords.run q p D δ ε slot quoted j listed before)

theorem actual (incoming : DirectReceipts.History (R) before) :
    NativeCappedMemoryEffects.History j.original.location (R) (projected) := by
  apply NativeRetimeRootEffects.receipts (pay) j.original.location (R) (out).1
  apply NativeSoftBodyEffects.run (loc) (R) (family) (fun _ => rfl) (slots) (code).leaders (code).program
      ((job).opening before) ((job).cap before) (initial)
  exact ⟨(fun _ h => by cases h),incoming,(fun _ h => by cases h),(fun _ h => by cases h)⟩

theorem ready (i : ReadyItems.Registration (R)) (fresh : i.id∉before.physical.spent) :
    NativeReadyChronology.History i j.original.location (projected) := by
  apply NativeRetimeRootEffects.purchases (pay) j.original.location (R) (out).1 i
  apply NativeSoftBodyEffects.purchases (loc) (R) (family) (fun _ => rfl) (slots) (code).leaders i (code).program
      ((job).opening before) ((job).cap before) (initial)
  exact ⟨(fun _ h => by cases h),(fun h => (fresh h).elim),(fun _ h => by cases h)⟩

end UndirectedSSSP.NativeQuotedRootEffects
