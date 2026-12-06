import NativeCappedPriorityEntry

/-! Run the true memory-job list with one direct-address raw bank
shared by all roots. The boot indices and numbered writer table are
shared, and the raw ticket order is constructed once. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedPriorityAgenda
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeCappedPriorityEntry (spec)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
def run (compare : DecidableLE ℝ) :
    NativeCappedRootAgenda.Result (spec q p D δ ε slot) (L).seeds (L).jobs (GraphForest.initial (A:=H) (L).source) := by
  let book := GraphForest.initial (A:=H) (L).source
  let order := NativeCappedPriorityEntry.shared q p D δ ε slot
  let prepared := NativeCappedMemoryForest.jobs q p D δ ε slot
  let index := NativeArchiveIndex.empty D.count (extent)
  let store := IndexedPassiveRetirement.Storage.load (addr) book.physical.bank
  let result := NativeCappedRootAgenda.run (spec q p D δ ε slot) (L).seeds (roots) (addr) compare
    (NativeCappedPriorityEntry.openRoot q p D δ ε slot compare order) prepared book index store
    ⟨NativeArchiveIndex.empty_agrees _,fun _ no => by cases no⟩ (IndexedPassiveRetirement.Storage.load_view _ _)
    (fun _ no => by cases no) ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,
      (fun _ no => by cases no),(fun _ no => by cases no),(fun _ no => by cases no)⟩
  exact (NativeCappedMemoryForest.jobs_exact q p D δ ε slot) ▸ result

end UndirectedSSSP.NativeCappedPriorityAgenda
