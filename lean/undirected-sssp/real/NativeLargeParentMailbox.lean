import NativeLargeMailboxFloors
import NativeLargeResidentDirectory

/-! Each occupied physical directory slot clears its own mailbox and
posts exactly the writes returned by its already installed program. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeParentMailbox
open scoped NNReal
open NativeOrdinaryWorldBanks (Pages pages)
open NativeLargePivots (Stage)
open NativeLargeExteriorReceipts (Deposit)
open NativeLargeMountedPrograms (Operator)
open NativeLargeResidentDirectory (Slot Request advance)
open NativeLargeMailboxFloors (Floors Exact)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
set_option quotPrecheck false
set_option maxHeartbeats 800000
local notation "D" => Deposit es s
local notation "B" => NativeLargeMailbox.Bank p pos out
local notation "who" => fun d : D => NativeLargeInternalRows.owner p pos out (NativeWideBlocks.index d.head)
local notation "cost" => fun d : D => d.cost
local notation "O" => Option (Operator B D)
local notation "R" => Fin (4*n)

def Writes (r : R) : O→Prop
  | none => True
  | some op => ∀f mem b,(op.step f mem b).2.1=NativeLargeMailbox.post p pos out (op.step f mem b).2.2 (b.write r [])

theorem mounted (C : Nat) (positive : 0<C) (r : R) :
    Writes p pos out r ((NativeLargeMountedPrograms.table p pos out C positive).get r) := by
  rw [NativeLargeMountedPrograms.read]
  unfold NativeLargeMountedPrograms.root
  split
  · trivial
  · split
    · intro f mem b
      rfl
    · intro f mem b
      rfl

def changed (r : R) (o : O) (table : Floors (4*n)) (ds : List D) :=
  if o.isSome then NativeLargeMailboxFloors.post who cost ds (table.write r none) else table

theorem updated (r : R) (o : O) (law : Writes p pos out r o) (request : Request o) (old : Slot o)
    (b : B) (table : Floors (4*n)) (ok : Exact p pos out table b) :
    let run := advance o request old b
    Exact p pos out (changed p pos out r o table run.2.2) run.2.1 := by
  cases o with
  | none => exact ok
  | some op =>
    obtain ⟨frame,lo,top⟩ := request
    let mem := old.getD (op.initial lo top)
    let run := op.step frame mem b
    change Exact p pos out (NativeLargeMailboxFloors.post who cost run.2.2 (table.write r none)) run.2.1
    rw [show run.2.1=NativeLargeMailbox.post p pos out run.2.2 (b.write r []) from law frame mem b]
    exact NativeLargeMailboxFloors.posted p pos out (NativeLargeMailboxFloors.cleared p pos out ok r) _

end UndirectedSSSP.NativeLargeParentMailbox
