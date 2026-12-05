import NativeAssignedMountedService
import NativeAssignedMountedWords
import NativePreparedQuotedSourceObservation

/-! One source-compatible choice of physical handles is live in the
actual assigned/promoted agenda. The zero-key source observation belongs
to that same executed family. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace UndirectedSSSP.NativeAssignedMountedObservations
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeRoles (Address)
open NativeCopiedRows (Copy)
open NativeMemoryJobs (Handle capacity)
open NativeOldRegistration (base)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "K" => capacity q D
local notation "par" => NativeRadialCompiler.parameters N
local notation "G" => geometry q par
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "fibers" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "cfg" => NativeAssignedMountedService.configuration fees f eps η
local notation "L" => NativeAssignedMountedService.layout fees f eps η

def native (pick : Address N→Fin K) (a : Address N) : Handle q D :=
  NativeMemoryCopies.lift (⟨a,pick (base a)⟩ : Copy N K) 0

def Chosen (pick : Address N→Fin K) :=
  (∀v,pick v≤(fibers).last v) ∧
    ∀o,NativeFiberSelectedPaths.active q par o →
      Nonempty (NativeFiberSelectedPaths.path q par (fibers) ε o.tail) →
      ∃r : NativeMountedMemoryCoverage.Routed fees f eps o,
        r.left=pick (base o.tail) ∧ r.right=pick (base o.head) ∧
        NativeAssignedMountedWords.Record fees f eps η o r

theorem common (nonnegative : 0≤η) :
    ∃pick : Address N→Fin K,pick ⟨q.source,.hard⟩=0 ∧ Chosen fees f eps η pick := by
  obtain ⟨pick,first,bounded,rows⟩ := NativeAssignedMountedWords.common fees f eps η nonnegative
  exact ⟨pick,first,bounded,rows⟩

theorem live {pick : Address N→Fin K} (chosen : Chosen fees f eps η pick) (a : Address N) :
    (L).placement.live (native fees f eps pick a)=true := by
  have on := NativeMountedMemoryCommon.live fees f eps pick chosen.1 a
  let prior := NativeMemoryRegistration.prior q par D ε 0
  exact (NativeMemoryCopies.native_live G prior.placement (fun _=>0)
    (⟨a,pick (base a)⟩ : Copy N K) on).1

theorem source_live : (L).placement.live (L).source=true := by
  let a : Copy N K := ⟨⟨q.source,.hard⟩,0⟩
  have positive := NativeMountedMemoryCommon.occupied fees f eps a.role
  have on : NativeMarkedFiberJobs.live (D).count (D).names a=true := decide_eq_true positive
  let prior := NativeMemoryRegistration.prior q par D ε 0
  exact (NativeMemoryCopies.native_live G prior.placement (fun _=>0) a on).1

variable (routing : NativeAssignedMountedService.Routing fees f eps η) (compare : DecidableLE ℝ)
local notation "O" => NativePreparedQuotedObservations.Seen q par D (cfg) routing compare

theorem source :
    ∃x : O (L).source,x.record.2.direct (L).source=some 0 ∧ x.record.1.key=0 :=
  NativePreparedQuotedSourceObservation.source q par D (cfg) routing compare (source_live fees f eps η)

theorem chosen_source {pick : Address N→Fin K} (first : pick ⟨q.source,.hard⟩=0) :
    let a := native fees f eps pick ⟨q.source,.hard⟩
    ∃x : O a,x.record.2.direct a=some 0 ∧ x.record.1.key=0 := by
  intro a
  have eq : a=(L).source := by
    unfold a native
    rw [show base ⟨q.source,.hard⟩=⟨q.source,.hard⟩ from rfl,first]
    rfl
  rw [eq]
  exact source fees f eps η routing compare

end UndirectedSSSP.NativeAssignedMountedObservations
