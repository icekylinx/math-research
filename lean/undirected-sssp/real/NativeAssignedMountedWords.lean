import NativeAssignedMountedMotion
import NativeMountedMemoryCommon

/-! The initial native choice passes through the assigned-LCA front cars and
the promoted body packets. An operation retains its independent ready lane,
both band selections, and the actual frozen or paid working clock. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedMountedWords
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeCopiedRows (Copy)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOldRegistration (Demand test)
open NativeAtomCopyDispatch (digit)
open NativeMountedMemoryCoverage (Routed)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 900000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "K" => NativeMemoryJobs.capacity q D
local notation "par" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q par
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T (par).guard
local notation "M" => NativeBodyMemory.fromGeometry G
variable (η : ℝ)
local notation "inside" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "large" => (show 1≤(par).guard by norm_num [NativeRadialCompiler.parameters])
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "L" => NativeAssignedPromotedJobs.program q par D ε 0 (inside) ε.coe_nonneg (large) η (μ) (μpos)
local notation "pt" => NativeAssignedPromotedJobs.clock q par D ε 0 (inside) ε.coe_nonneg (large) η (μ)
local notation "first_" => NativeAssignedPromotedJobs.start q par D ε 0 (inside) ε.coe_nonneg (large)
local notation "fibers" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback


def Record : (o : Demand E)→Routed fees f eps o→Prop
  | .original _ op,r =>
      ∀v∈NativeBodyMemory.operationVariants G M op,∀launch : Fin 2,∃a b : Fin 2,
      let z := NativeMemoryCopies.row (NativeMountedMemoryDispatch.original fees f eps r) a b (NativeMemoryLaunch.lane op.dispatch a launch)
      z∈NativeCopiedRows.register ops (L).placement (L).permits ∧
      (NativeMemoryCopies.tracks op.tail.role=true → NativeMemoryCopies.read M z.tail=some v.band.tail) ∧
      (NativeMemoryCopies.tracks op.head.role=true → NativeMemoryCopies.read M z.head=some v.band.head) ∧
      (NativeMemoryCopies.tracks op.tail.role=false → a=0) ∧ (NativeMemoryCopies.tracks op.head.role=false → b=0) ∧
      test (NativeDelays.operation ε (par).guard T op).work ((first_) z.tail) ((first_) z.head)=true ∧
      (NativeMemoryTargets.direction z.tail.role.role=none → NativeMemoryTargets.direction z.head.role.role=some false →
        test (NativeDelays.operation ε (par).guard T op).work (pt z.tail) (pt z.head)=true) ∧
      test (max (NativeDelays.operation ε (par).guard T op).work
        (max (2*η*NativeBodyMemory.radius G z.tail.site) (2*η*NativeBodyMemory.radius G z.head.site))) (pt z.tail) (pt z.head)=true
  | .host w,r =>
      let x := NativeMemoryCopies.lift (⟨⟨w.host,.hard⟩,r.left⟩ : Copy N K) 0
      let y := NativeMemoryCopies.lift (⟨⟨w.guest,.late⟩,r.right⟩ : Copy N K) 0
      ⟨x,.direct x.index.val,[.hostWake (NativeCopiedRows.fire T (L).placement y) w.beta]⟩∈(NativeCopiedReceipts.compiled L).batches ∧
        test ((ε:ℝ)*w.beta) (pt x) (pt y)=true

theorem record (nonnegative : 0≤η) (demand : Demand E) (made : demand.Generated (par).guard T)
    (r : Routed fees f eps demand) : Record fees f eps η demand r := by
  cases demand with
  | original num op =>
    intro v legal launch
    obtain ⟨a,b,listed,tail,head,frozenTail,frozenHead⟩ := NativeMountedMemoryDispatch.variant fees f eps 0 η made r v legal launch
    let z := NativeMemoryCopies.row (NativeMountedMemoryDispatch.original fees f eps r) a b (NativeMemoryLaunch.lane op.dispatch a launch)
    have paid : z∈NativeCopiedRows.register ops (L).placement (L).permits :=
      (NativeAssignedMountedRows.rows q par D ε 0 (inside) ε.coe_nonneg (large) η z).mpr listed
    exact ⟨a,b,paid,tail,head,frozenTail,frozenHead,NativeAssignedMountedRows.first q par D ε 0 (inside) ε.coe_nonneg (large) η z paid,
      NativeAssignedMountedMotion.frozen q par D ε 0 (inside) ε.coe_nonneg (large) η z paid,
      NativeAssignedMountedMotion.edge q par D ε 0 (inside) ε.coe_nonneg (large) η nonnegative z paid⟩
  | host w =>
    let a : Copy N K := ⟨⟨w.host,.hard⟩,r.left⟩
    let b : Copy N K := ⟨⟨w.guest,.late⟩,r.right⟩
    let prior := NativeMemoryRegistration.prior q par D ε 0
    have atA := (NativeMemoryCopies.native_live G prior.placement (fun _=>0) a r.warm).1
    have atB := (NativeMemoryCopies.native_live G prior.placement (fun _=>0) b r.resident).1
    refine ⟨NativeCopiedRows.compiled_wake T (par).guard (L).placement (L).permits made _ _ atA atB,?_⟩
    exact NativeAssignedMountedMotion.hook q par D ε 0 (inside) ε.coe_nonneg (large) η w made _ _ r.warm r.resident r.paid

/-- A single choice works simultaneously for every reachable generated
letter, including the source and every choice of the memory band's lane. -/
theorem common (nonnegative : 0≤η) :
    ∃pick : NativeRoles.Address N→Fin K,pick ⟨q.source,.hard⟩=0 ∧ (∀v,pick v≤(fibers).last v) ∧
      ∀o,NativeFiberSelectedPaths.active q par o → Nonempty (NativeFiberSelectedPaths.path q par (fibers) ε o.tail) →
      ∃r : Routed fees f eps o,r.left=pick (NativeOldRegistration.base o.tail) ∧ r.right=pick (NativeOldRegistration.base o.head) ∧
        Record fees f eps η o r := by
  obtain ⟨pick,zero,bounded,posted⟩ := NativeMountedMemoryCommon.common fees f eps η nonnegative
  refine ⟨pick,zero,bounded,?_⟩
  intro o selected reachable
  obtain ⟨r,left,right,_⟩ := posted o selected reachable
  exact ⟨r,left,right,record fees f eps η nonnegative o selected.1 r⟩

end UndirectedSSSP.NativeAssignedMountedWords
