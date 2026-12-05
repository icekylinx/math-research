import NativeSoftBodyReplayAgenda
import NativeSoftBodyReplayCoverage

/-! The first residual vector belongs to this root call. An owned price
crossing an actual prepared root is posted before the call, and every live
registered copy from such a slab passes its real body callback gate. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2800000
namespace UndirectedSSSP.NativeSoftBodyReplayRootCoverage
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

local notation "spec_" => NativeSoftBodyGrowingAgenda.spec q p D cfg routing
local notation "ret" => NativeSoftBodyGrowingAccounts.State (extent) (geometry q p).bodyCount
local notation "validRet" => fun (s : ret) book => NativeSoftBodyFrontierTransaction.Valid (addr) (own) (roots).get (degree) book s.raw

theorem fresh (compare : DecidableLE ℝ) (dir : NativeSoftBodyPositions.Directory (addr) (bodies))
    (ranks : Vector (Nat×Nat) (extent)) (numbered : ranks=NativeSoftBodyGrowingPrepared.positions q p D cfg)
    (pr : Pr) (book : Book H H) (idx : NativeArchiveIndex.Tables D.count (extent)) (s : ret)
    (vi : IndexedRootForest.Valid (roots) book idx) (ok : (validRet) s book)
    (enabled : GraphForest.rootEnabled (L).seeds book pr.job.root.val=true) (good : (spec_).valid book) :
    let out := NativeSoftBodyGrowingAgenda.openRoot q p D cfg routing compare dir ranks numbered pr book idx s vi ok enabled good
    ∃row,out.store.history=row::s.history := by
  exact ⟨_,rfl⟩

variable (pr : Pr)
local notation "loc" => NativePreparedQuotedService.location q p D cfg (routing pr.job pr.listed) pr.job pr.listed
local notation "tree" => NativePreparedQuotedService.tree q p D cfg (routing pr.job pr.listed) pr.job pr.listed
local notation "family" => NativeSoftBodyBusiness.atSite (loc) (R) (bodies) (owner (T))

private theorem portRoot : (loc).ports.root=pr.job.root.val := by
  change pr.job.original.location.ports.root=pr.job.root.val
  have eqn (j : J) (inside : j∈(L).jobs) : j.original.location.ports.root=j.root.val := by
    obtain ⟨i,_,found⟩ := List.mem_filterMap.mp inside
    obtain ⟨sites,read,rfl⟩ := (NativeFiberJobs.shape ..).mp found
    rfl
  exact eqn pr.job pr.listed

theorem retirement (state : Saved) (book : Book H H) (valid : (agrees) state book)
    (k : Fin (D.count+1)) (from_ : state.index.calendar.cursor≤k.val) (upto : k.val≤pr.job.root.val)
    (t : H) (z : ℝ) (saved : ((addr).slot t,z)∈state.index.calendar.slabs.get k)
    (j : Fin (geometry q p).bodyCount) (owned : owner (T) t=some j) (registered : t∈(R).tickets)
    (site : MarkTree.Site (tree)) (a : H) (callback : (loc).handle site=some a) (atBody : owner (T) a=some j)
    (cuts : H→NativeCuts.Cut ℝ) (price : ℝ≥0) (raw : book.physical.bank.raw t=some price) (key : ℝ) :
    let awake := NativeSoftBodyReplayRuntime.wake (own) pr.job.root state
    (addr).slot t∈awake.retained.raw.inbox.pending.get j ∧
      ((ClosedPhysicalRoot.work (loc).ports ((family) site) cuts a key book).1.physical.bank.done t).isSome=true := by
  have owns : (own) ((addr).slot t)=some j := by simpa only [(addr).decode_slot] using owned
  let start : NativeSoftBodyReplayCalendar.State (extent) (geometry q p).bodyCount D.count :=
    ⟨state.retained.raw,state.index.calendar⟩
  have taken := NativeSoftBodyReplayCoverage.awakened (addr) (own) (roots).get (degree) book pr.job.root start
    valid.1 valid.2.early k from_ upto ((addr).slot t,z) saved j owns
  have old : (roots).get ((addr).slot t)<pr.job.root.val := taken.2
  have earlier : (loc).ports.ticketRoot t<(loc).ports.root := by
    rw [portRoot q p D cfg routing pr]
    change pr.job.original.location.ports.ticketRoot t<pr.job.root.val
    rw [NativePreparedQuotedPayments.home q p D cfg pr.job pr.listed]
    change (roots).get t.index<pr.job.root.val at old
    rw [NativeCopiedForest.rootTable_read] at old
    exact old
  have there : t∈((family) site).tickets := by
    unfold NativeSoftBodyBusiness.atSite
    rw [callback]
    simp only [Option.bind_some,atBody]
    exact (NativeSoftBodyBusiness.tickets (R) (bodies) j t).mpr ⟨registered,owned⟩
  have mono (x : H) : Monotone ((loc).ports.adjust x) := by
    intro u v le
    change pr.job.original.location.ports.adjust x u≤pr.job.original.location.ports.adjust x v
    rw [NativePreparedQuotedPayments.price q p D cfg pr.job pr.listed,NativePreparedQuotedPayments.price q p D cfg pr.job pr.listed]
    exact NativeCopiedRows.adjust_order _ _ x le
  exact ⟨taken.1,NativeSoftBodyReplayCoverage.retires book (loc).ports ((family) site) cuts a key mono t there earlier price raw⟩

end UndirectedSSSP.NativeSoftBodyReplayRootCoverage
