import NativeOrdinaryReadingBudget
import NativeOrdinaryOriginalOutput

/-! Combine the charged original-copy publications with recovery on those same labels. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOutputWork
open NativeSmallBranchInput (Input)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
local notation "published" => NativeOrdinaryReadingTotal.measured P (NativeOrdinaryTicketDispatch.stream P)
  (NativeOrdinaryDistributedAgenda.initial P (NativeOrdinaryDistributedAgenda.plans P))
local notation "rows" => (OriginalRows.build P.edges).get
local notation "r" => TightTreeRecovery.treeRun P.edges rows P.source (NativeOrdinaryOriginalOutput.result P)

theorem output : published+((r).pops+TightTreeRecovery.nativeTests rows r+(r).scans+(r).records.length+2*n)≤6*m+7*n+1 := by
  have book := NativeOrdinaryReadingTotal.total P
  have tree := NativeOrdinaryOriginalOutput.recovery_work P
  exact (Nat.add_le_add book tree).trans_eq (by omega)

end UndirectedSSSP.NativeOrdinaryOutputWork
