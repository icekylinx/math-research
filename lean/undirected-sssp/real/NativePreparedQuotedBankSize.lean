import NativePreparedQuotedLayout
import NativeSoftBodyPositions
import NativeSoftBodyFastRows
import NativeMemoryVolume

/-! The actual configured ticket bank and its shared position directory.
All bounds are obtained from its compiled roster; no bank-capacity
assumption is passed to the runtime. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativePreparedQuotedBankSize
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "T" => NativeRoles.table (geometry q p)
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "bank" => NativePreparedQuotedLayout.bank q p D cfg
local notation "addr" => NativeCopiedForest.addressing (L).source

theorem unique : (R).tickets.Nodup :=
  NativeSoftBodyFastRows.physical (T) (L).placement

theorem body (j : Fin (geometry q p).bodyCount) :
    ((bank).bank.get j).length≤((NativeBodyBoards.roster (T)).get j).length*(2*capacity q D) := by
  rw [(bank).order]
  exact NativeSoftBodyMemory.roster_size (T) (L).placement j

theorem total :
    ((List.finRange (geometry q p).bodyCount).map (fun j => ((bank).bank.get j).length)).sum≤
      7*q.addresses.size*(2*capacity q D) :=
  (NativeSoftBodyBusiness.volume (R) (NativeSoftBodyMemory.owner (T))).trans
    (NativeMemoryVolume.tickets (T) (L).placement)

theorem positions :
    (NativeSoftBodyPositions.entries (bank)).length≤7*q.addresses.size*(2*capacity q D) := by
  rw [NativeSoftBodyPositions.volume]
  exact total q p D cfg

theorem menu (dir : NativeSoftBodyPositions.Directory (addr) (bank))
    (j : Fin (geometry q p).bodyCount) :
    (dir.menu (some j)).entries.size=((bank).bank.get j).length := by
  have eq := congrArg List.length (dir.menu_entries (some j))
  simpa only [Array.length_toList,NativeSoftBodyBusiness.read,Option.elim_some] using eq

end UndirectedSSSP.NativePreparedQuotedBankSize
