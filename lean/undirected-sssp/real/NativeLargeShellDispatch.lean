import NativeLargeResidentDirectory

/-! A persistent service loop over the installed recursive roots of the actual large shell.
Every emitted deposit is counted in the same execution, over an arbitrary interleaving
of the parent's tickets. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeShellDispatch
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeExteriorReceipts (Deposit)
set_option quotPrecheck false

variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable (C : Nat) (positive : 0<C)
local notation "B" => NativeLargeMailbox.Bank p pos out
local notation "D" => Deposit es s

local notation "directory_" => (NativeLargeMountedPrograms.table p pos out C positive).get

abbrev Ticket := NativeLargeResidentDirectory.Ticket directory_

def execute (tickets : List (Ticket p pos out C positive)) :=
  NativeLargeResidentDirectory.execute directory_ tickets (NativeLargeMailbox.empty p pos out)

theorem exterior (tickets : List (Ticket p pos out C positive)) :
    (execute p pos out C positive tickets).outputs≤32*m+16*n :=
  (NativeLargeResidentDirectory.output_limit directory_ tickets (NativeLargeMailbox.empty p pos out)).trans
    (NativeLargeMountedPrograms.mass p pos out C positive)

end UndirectedSSSP.NativeLargeShellDispatch
