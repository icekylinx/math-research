import NativeAssignedPromotedJobs
import NativePromotedOperating
import NativeMountedCopyMemory

/-! Connect the copied registration and first working-price pass to the
assigned-LCA and promoted memory job on a mounted forest. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeAssignedMountedRows
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryCopies (drop)
open NativeCopiedRows (Copy Registered register)
open NativeOldRegistration (test)
open OrderedCuts (original)
open NativeMemoryOperating (currentRow strip)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (guard : 1≤p.guard)
  (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table (G)
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations (E) (T) p.guard
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "first_" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "firstJob" => NativeAssignedRegularExecution.program q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "prior" => NativeMemoryRegistration.prior q p D δ seed
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inside dp guard η (μ) (μpos)
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "ref_" => NativeMemoryRegistration.raw q p D δ η seed

/-- A change of physical slot does not lose or invent a numbered operation.
The registered tuple includes its independently selected launch lane. -/
theorem rows (r : currentRow q D) :
    r∈register (ops) (assigned).placement (assigned).permits ↔
      r∈register (ops) (ref_).placement (ref_).permits := by
  rw [NativeCopiedRows.register_exact,NativeCopiedRows.register_exact,
    NativeAssignedPromotedJobs.registered q p D δ seed inside dp guard η (μ) (μpos) r,
    NativeMemoryJobs.registered_price q p D δ η (μ) (μpos) seed r]
  have fixed : NativeOldRegistration.permits (NativeMemoryCopies.fibers (NativeMemoryJobs.firstFibers q p D δ)) δ p.guard T r=
      NativeOldRegistration.permits (NativeMemoryCopies.fibers (NativeMarkedFiberJobs.table D.count D.names D.fallback)) δ p.guard T r :=
    NativeExtremeAnchors.test_exact (NativeMemoryJobs.first q p D δ) _ _ _
  rw [fixed] <;> rfl

/-- The earlier pass receives the exact original endpoints of the selected
two-lane row and keeps its own physical clocks. -/
theorem stripped (r : currentRow q D) (issued : r∈register (ops) (assigned).placement (assigned).permits) :
    strip q D r∈register (ops) (firstJob).placement (firstJob).permits := by
  have stored := NativeMemoryOperating.unroll q p D δ η seed r ((rows q p D δ seed inside dp guard η r).mp issued)
  obtain ⟨num,x,y,launch,fee⟩ := (NativeCopiedRows.register_exact ..).mp stored
  have permits := NativeRegularOrderedPayments.permits_exact q p (NativeMemoryFirstRoster.order D) D.names D.count D.fallback
    (fun _=>0) (fun _=>0) D.positive δ seed (strip q D r)
  refine (NativeCopiedRows.register_exact ..).mpr ⟨num,?_,?_,launch,?_⟩
  · change (first_).live (strip q D r).tail=true
    rw [NativeAssignedRegularExecution.installed q p D δ seed inside dp guard (fun _=>0) (fun _=>0)]
    exact x
  · change (first_).live (strip q D r).head=true
    rw [NativeAssignedRegularExecution.installed q p D δ seed inside dp guard (fun _=>0) (fun _=>0)]
    exact y
  · exact (NativeAssignedRegularExecution.registered q p D δ seed inside dp guard (fun _=>0) (fun _=>0) _).trans
      (permits.symm.trans fee)

theorem first (r : currentRow q D) (issued : r∈register (ops) (assigned).placement (assigned).permits) :
    test (NativeDelays.operation δ p.guard (T) r.op).work ((before) r.tail) ((before) r.head)=true :=
  NativeAssignedRegularExecution.operation q p D δ seed inside dp guard (fun _=>0) (fun _=>0) (strip q D r)
    (stripped q p D δ seed inside dp guard η r issued)

theorem keys (a b : Handle q D) (onA : NativeMarkedFiberJobs.live D.count D.names (drop a)=true)
    (onB : NativeMarkedFiberJobs.live D.count D.names (drop b)=true)
    (same : original ((before) a)=original ((before) b)) :
    original (NativeMarkedFiberJobs.location D.count D.names D.fallback (drop a))=
      original (NativeMarkedFiberJobs.location D.count D.names D.fallback (drop b)) := by
  unfold NativeAssignedPromotedJobs.start at same
  rw [NativeAssignedRegularExecution.installed q p D δ seed inside dp guard (fun _=>0) (fun _=>0)] at same
  exact NativeAssignedRegularCoverage.original_keys q p D δ seed inside dp guard (drop a) (drop b) onA onB same

theorem apart (r : currentRow q D) (onA : NativeMemoryJobs.enabled q p D r.tail=true)
    (onB : NativeMemoryJobs.enabled q p D r.head=true) : original ((before) r.tail)≠original ((before) r.head) := by
  intro same
  have a := (Bool.and_eq_true_iff.mp onA).1
  have b := (Bool.and_eq_true_iff.mp onB).1
  have old := keys q p D δ seed inside dp guard _ _ a b same
  have eq := NativeLaneIdentity.one_site D.names D.count D.fallback (drop r.tail) (drop r.head) a b old
  change r.op.tail.site=r.op.head.site at eq
  have split := NativeRoundRegistration.quotient_nonloop q r.op.id
  obtain ⟨edge,read,_,incidence⟩ := r.op.original
  rw [Option.some.inj read] at split
  rcases incidence with ⟨l,k⟩|⟨l,k⟩
  · exact split (l.trans (eq.trans k.symm))
  · exact split (l.trans (eq.symm.trans k.symm))

open NativeShadowSeeds (seed back)
theorem mounted_root {q : mask.Quotient} {limit : Nat}
    {prep : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (back q limit)}
    {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit prep index ε}
    (fees : NativeMemoryGraft.Fees q ε) (f : NativeGraftedClocks.Forest bank) (eps : 0<ε) :
    (NativeMountedCopyMemory.forest fees f eps).fallback.tree<(NativeMountedCopyMemory.forest fees f eps).count := by
  have positive : 0<q.addresses.size := Nat.zero_lt_of_lt q.source.isLt
  let v : NativeWideDefining.Vertex q := ⟨0,by omega⟩
  obtain ⟨i,_,_⟩ := f.find v
  exact Nat.zero_lt_of_lt i.isLt

end UndirectedSSSP.NativeAssignedMountedRows
