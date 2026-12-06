import NativeAssignedMountedScopes
import NativeMemoryShort

/-! The concrete old working fee of a registered short same-body edge
fits the selected nonreset bottom. Its occupied final endpoints
therefore share a physical container or pass at zero. Reverse active and
forward passive memory selection use the same advancing-band calculation. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedMountedShort
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeOldRegistration (test)
open NativeMemoryRegistration (raw micro)
open NativeMemoryCopies (read tracks)
open NativeMemoryTargets (direction budget)
open NativeBodyMemory (radius native choices)
open OrderedCuts (Hierarchy Location)
open MemoryBands (Band advance)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard

open NativeMemoryShort (amount work monotone receipt)
variable (δ : ℝ) (seed : Fin (capacity q D)) (inRoot : D.fallback.tree<D.count) (dp : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inRoot dp guard η (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "priorClock" => NativeAssignedPromotedJobs.start q p D δ seed inRoot dp guard
local notation "afterClock" => NativeAssignedPromotedJobs.clock q p D δ seed inRoot dp guard η (micro q)
local notation "scope_" => NativeAssignedMountedScopes.scope q p D δ seed inRoot dp guard η
theorem pass (gap : 12*δ≤η) (r : NativeMemoryOperating.currentRow q D)
    (stored : r∈NativeCopiedRows.register ops (assigned).placement (assigned).permits)
    (front : Bool) (left : direction r.tail.role.role=some front) (right : direction r.head.role.role=some front)
    (noH₁ : r.tail.role.role≠.late) (noH₂ : r.head.role.role≠.late)
    (j : Fin (geometry q p).bodyCount)
    (oa : (G).owner.get r.tail.site=some j) (oz : (G).owner.get r.head.site=some j)
    (short : (((E).get r.op.id).weight:ℝ)≤4*max (radius G r.tail.site) (radius G r.head.site))
    (past next : Band ℝ)
    (nativeRead : native M (if front then r.tail.site else r.head.site)=some next)
    (oldRead : read M (if front then r.head else r.tail)=some (some past))
    (newRead : read M (if front then r.tail else r.head)=some (some (advance past next false)))
    (nonreset : next.index<past.index → next.index+1≥past.index ∧ past.segment=next.segment) :
    ((priorClock r.tail).tree=(priorClock r.head).tree ∧
      scope_ r.tail=scope_ r.head) ∨
      test 0 (afterClock r.tail) (afterClock r.head)=true := by
  obtain ⟨id,onA,onZ,_,_⟩ := (NativeCopiedRows.register_exact ..).mp stored
  have roles := NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx id)
  have a := (NativeMemoryJobs.roster_exact q p D r.tail).mpr ⟨roles.1,onA⟩
  have z := (NativeMemoryJobs.roster_exact q p D r.head).mpr ⟨roles.2.1,onZ⟩
  have ep : 0≤η := by linarith
  have paid := NativeAssignedMountedRows.first q p D δ seed inRoot dp guard η r stored
  rw [work q p D r δ j oa oz] at paid
  have w₀ : 0≤(((E).get r.op.id).weight:ℝ) := NNReal.coe_nonneg _
  have a₀ : 0≤radius G r.tail.site := NNReal.coe_nonneg _
  have z₀ : 0≤radius G r.head.site := NNReal.coe_nonneg _
  have nn := mul_nonneg dp ((add_nonneg (add_nonneg w₀ a₀) z₀))
  apply NativeAssignedMountedScopes.pass q p D δ seed inRoot dp guard η ep j _ _ a z (by simpa only [NativeRoles.table_read] using oa)
    (by simpa only [NativeRoles.table_read] using oz) front left right
  all_goals cases front
  all_goals simp only [ite_true,Bool.false_eq_true,ite_false] at nativeRead oldRead newRead ⊢
  · have chosen := NativeMemoryOrder.short_nondecrease G (NativeMemoryRegistration.soft q p) oa oz (receipt q p D _ _ oldRead) nativeRead nonreset
    rw [amount q p D _ _ _ oldRead noH₁,amount q p D _ _ _ newRead noH₂]
    exact mul_le_mul_of_nonneg_left chosen ep
  · have chosen := NativeMemoryOrder.short_nondecrease G (NativeMemoryRegistration.soft q p) oz oa (receipt q p D _ _ oldRead) nativeRead nonreset
    rw [amount q p D _ _ _ oldRead noH₂,amount q p D _ _ _ newRead noH₁]
    exact mul_le_mul_of_nonneg_left chosen ep
  · have bill := NativeMemoryOrder.short_nondecrease_paid G (NativeMemoryRegistration.soft q p) oa oz (receipt q p D _ _ oldRead) nativeRead nonreset short dp gap le_rfl
    rw [amount q p D _ _ _ newRead noH₂]
    exact monotone nn bill.2 _ _ paid
  · rw [max_comm] at short
    have bill := NativeMemoryOrder.short_nondecrease_paid G (NativeMemoryRegistration.soft q p) oz oa (receipt q p D _ _ oldRead) nativeRead nonreset short dp gap le_rfl
    rw [amount q p D _ _ _ newRead noH₁]
    apply monotone nn _ _ _ paid
    exact (by linarith only [bill.2])

end UndirectedSSSP.NativeAssignedMountedShort
