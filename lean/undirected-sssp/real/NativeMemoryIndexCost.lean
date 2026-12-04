import NativeMemoryIndexedPlacement

/-! Measured parent-directory comparisons, doubling-table reads and
writes, and batches of shared highest-affordable queries. The counters
refer to those concrete primitives; the surrounding forest assembly
and placement installation retain their separate ledgers. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryIndexCost
open NativeVirtualParents (Times assemble)
open AffordablePlacement (Container)
open NativeMemoryAffordableIndex (Cache prepare query)
variable {g : MarkTree.Tree ℝ}
variable (times : Times g) (sites : List (Container g))
local notation "count" => (assemble times sites).parents.rows.length

def setup : Nat :=
  (NativeMemoryAssemblyIndex.build times sites).comparisons+
    (prepare times sites).levels.reads+(prepare times sites).levels.writes

theorem preparation : setup times sites≤(4*count+1)*Accounting.bits count+count := by
  have parents := NativeMemoryAssemblyIndex.work times sites
  have levels := (NativeMemoryJumpTable.work (NativeMemoryAssemblyIndex.build times sites).pointers (Accounting.bits count)).1
  change (prepare times sites).levels.reads+(prepare times sites).levels.writes=(3*count+1)*Accounting.bits count at levels
  unfold setup
  calc
    _=(NativeMemoryAssemblyIndex.build times sites).comparisons+
      ((prepare times sites).levels.reads+(prepare times sites).levels.writes) := by omega
    _≤count*(Accounting.bits count+1)+(3*count+1)*Accounting.bits count := by rw [levels];omega
    _=(4*count+1)*Accounting.bits count+count := by ring

def batch (cache : Cache n) (requests : List (ℝ×Fin n)) : List (Fin n×Nat) :=
  requests.map (fun p => query cache p.1 p.2)

theorem queries (requests : List (ℝ×Fin count)) :
    ((batch (prepare times sites) requests).map Prod.snd).sum=requests.length*Accounting.bits count := by
  induction requests with
  | nil => simp [batch]
  | cons req rest ih =>
    simp only [batch,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul] at ih ⊢
    rw [NativeMemoryAffordableIndex.comparisons,ih,Nat.add_comm]

theorem payload :
    (NativeMemoryIndexedPlacement.build times sites).nodes.toArray.size+
    (prepare times sites).widths.toArray.size+(prepare times sites).parents.toArray.size=3*count := by
  simp only [Vector.size_toArray]
  omega

theorem levels : (prepare times sites).levels.rows.size=Accounting.bits count :=
  (NativeMemoryJumpTable.work (NativeMemoryAssemblyIndex.build times sites).pointers (Accounting.bits count)).2

end UndirectedSSSP.NativeMemoryIndexCost
