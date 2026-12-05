import NativeSoftBodyGrowingAgenda
import NativeSoftBodyReplayRuntime

/-! Drive replay from the actual original-job activation. Consume the
elapsed root buckets before entering and arm exactly the freshly archived
residual after the same execution finishes. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2800000
namespace UndirectedSSSP.NativeSoftBodyReplayAgenda
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeSoftBodyGrowingPrepared (Prepared)
open NativePreparedQuotedEntries (Entry)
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
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D cfg routing
local notation "Pr" => Prepared q p D cfg routing
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "own" => fun i => owner (T) ((addr).decode i)
local notation "degree" => fun t => ((R).internal t).length
local notation "bodies" => NativePreparedQuotedLayout.bank q p D cfg
local notation "Saved" => NativeSoftBodyReplayRuntime.State (extent) (geometry q p).bodyCount D.count
local notation "agrees" => fun (s : Saved) book =>
  NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) book s.retained.raw ∧
    NativeSoftBodyReplayRuntime.Ledger (roots).get s

def openRoot (compare : DecidableLE ℝ) (dir : NativeSoftBodyPositions.Directory (addr) (bodies))
    (ranks : Vector (Nat×Nat) (extent)) (numbered : ranks=NativeSoftBodyGrowingPrepared.positions q p D cfg) :
    NativeCappedObserverAgenda.Open (NativeSoftBodyGrowingAgenda.spec q p D cfg routing) (L).seeds (agrees) (roots) := by
  intro pr book idx saved valid storage enabled good
  let j := pr.job
  let awake := NativeSoftBodyReplayRuntime.wake (own) j.root saved
  have started := NativeSoftBodyReplayRuntime.woke (addr) (own) (roots).get (degree) j.root book saved storage.1 storage.2
  let out := NativeSoftBodyGrowingAgenda.openRoot q p D cfg routing compare dir ranks numbered
    pr book idx awake.retained valid started.1 enabled good
  let adjust := fun x z => j.original.location.ports.adjust ((addr).decode x) z
  let next := NativeSoftBodyReplayRuntime.close (roots).get j.root adjust awake out.store
  have kept := NativeSoftBodyReplayRuntime.closed (roots).get j.root adjust awake started.2 out.store
  exact ⟨out.entry,next,out.job_eq,out.before_eq,out.prefix_,⟨out.bank,kept⟩,out.valid⟩

def run (compare : DecidableLE ℝ) :
    NativeSoftBodyRetainedAgenda.Outcome (NativeSoftBodyGrowingAgenda.spec q p D cfg routing) (L).seeds (agrees) (L).jobs
      (GraphForest.initial (A:=H) (L).source) := by
  let book := GraphForest.initial (A:=H) (L).source
  let index := NativeArchiveIndex.empty D.count (extent)
  let directory := NativeSoftBodyPositions.prepare (addr) (bodies)
  let ranks := NativeSoftBodyGrowingPrepared.positions q p D cfg
  let raw := NativeSoftBodyFrontierTransaction.start (b:=(geometry q p).bodyCount) (addr) book
  let store := NativeSoftBodyReplayRuntime.initial D.count raw
  let out := NativeSoftBodyRetainedAgenda.run (NativeSoftBodyGrowingAgenda.spec q p D cfg routing) (L).seeds (agrees) (roots) compare
    (openRoot q p D cfg routing compare directory ranks rfl) (NativeSoftBodyGrowingPrepared.jobs q p D cfg routing)
    book index store ⟨NativeArchiveIndex.empty_agrees _,fun _ h => by cases h⟩
    ⟨NativeSoftBodyFrontierTransaction.initial (addr) (own) (roots).get (degree) book (fun _ => rfl),
      NativeSoftBodyReplayRuntime.blank (roots).get raw⟩
    (fun _ h => by cases h)
    ⟨PhysicalBusiness.initial_sound _ _ _ (L).source rfl,(fun _ h => by cases h),(fun _ h => by cases h),(fun _ h => by cases h)⟩
  exact (NativeSoftBodyGrowingPrepared.listed_jobs q p D cfg routing) ▸ out

theorem charged (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    out.carry.delivered+NativeSoftBodyReplayCalendar.stock out.carry.index.calendar=out.carry.index.calendar.placed ∧
      out.carry.index.calendar.placed≤out.carry.index.visits ∧ out.carry.index.calendar.inspected≤D.count := by
  let out := run q p D cfg routing compare
  have ledger := out.valid.2
  exact ⟨ledger.mass,ledger.charged,ledger.bucketReads.le.trans ledger.bound⟩

end UndirectedSSSP.NativeSoftBodyReplayAgenda
