import NativeLargeParentMailbox
import NativeLargeParentClock

/-! Dispatch a parent opening at a physical copy using the installed
address, indexed mailbox minimum, permanent cursor, and resident checkpoint.
No child-frame schedule is supplied by the caller. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeParentDispatch
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeOrdinaryWorldBanks (Pages pages)
open NativeLargePivots (Stage)
open NativeLargeExteriorReceipts (Deposit)
open NativeLargeMountedPrograms (Operator)
open NativeLargeResidentDirectory (Request)
open NativeLargeMailboxFloors (Floors)
open NativeClockMachine (Memo Parent)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local notation "D" => Deposit es s
local notation "B" => NativeLargeMailbox.Bank p pos out
local notation "owner" => NativeLargeInternalRows.owner p pos out
local notation "who" => fun d : D => owner (NativeWideBlocks.index d.head)
local notation "cost" => fun d : D => d.cost
local notation "R" => Fin (4*n)

structure Directory where
  entries : Vector (Option (Operator B D)) (4*n)
  writes : ∀r,NativeLargeParentMailbox.Writes p pos out r (entries.get r)
  bound : (∑r : Fin (4*n),(entries.get r).elim 0 Operator.limit)≤32*m+16*n

def install (C : Nat) (positive : 0<C) : Directory p pos out :=
  ⟨NativeLargeMountedPrograms.table p pos out C positive,NativeLargeParentMailbox.mounted p pos out C positive,
    NativeLargeMountedPrograms.mass p pos out C positive⟩

variable (compiled : Directory p pos out)
local notation "directory_" => compiled.entries.get

structure Counts where
  tests : Nat := 0
  setup : Nat := 0
  probes : Nat := 0
  frames : Nat := 0

structure Execution (k : Nat) (Memory Bank : Type) where
  physical : NativeLargeResidentDirectory.State Memory Bank
  minima : Floors k
  cursors : Pages (fun _ : Fin k => Option Memo)
  work : Counts

abbrev State := Execution (4*n) (NativeLargeResidentDirectory.Memory directory_) B
local notation "S" => State p pos out compiled

def origin : D := ⟨LocalCopies.native s .inward,none,0,.nil⟩

def start : S :=
  let d := origin (es:=es) (s:=s)
  let mail := NativeLargeMailbox.put p pos out d (NativeLargeMailbox.empty p pos out)
  let minima := NativeLargeMailboxFloors.put who cost d (pages (fun _ => none))
  ⟨NativeLargeResidentDirectory.begin_ directory_ mail,minima,pages (fun _ => none),{}⟩

def frame (r : R) (current : S) (request : Request (directory_ r)) : S :=
  let next := NativeLargeResidentDirectory.applyFrame directory_ current.physical ⟨r,request⟩
  {current with physical := next.1, minima := NativeLargeParentMailbox.changed p pos out r (directory_ r) current.minima next.2,
    work := {current.work with frames := current.work.frames+1}}

def visit {tag : Option ℝ} (parent : Parent tag) (copy : LocalCopies.Copy n) (current : S) : S :=
  let r := owner (NativeWideBlocks.index copy)
  let visit := NativeLargeParentClock.plan parent (current.cursors.read r)
    (fun _ => (current.minima.read r).map (fun v => (v:ℝ))) (directory_ r)
  let state := {current with cursors := current.cursors.write r visit.cursor,
    work := {current.work with tests := current.work.tests+visit.tests, setup := current.work.setup+visit.setup,
      probes := current.work.probes+visit.probes}}
  visit.frames.foldl (frame p pos out compiled r) state

def Sound (current : S) : Prop :=
  NativeLargeMailboxFloors.Exact p pos out current.minima current.physical.mail ∧
    NativeLargeResidentDirectory.tally directory_ current.physical.slots=current.physical.outputs

theorem initial : Sound p pos out compiled (start p pos out compiled) :=
  ⟨NativeLargeMailboxFloors.put_exact p pos out (NativeLargeMailboxFloors.empty p pos out) _,
    NativeLargeResidentDirectory.initial directory_ _⟩

theorem frame_sound (r : R) (current : S) (request : Request (directory_ r)) (valid : Sound p pos out compiled current) :
    Sound p pos out compiled (frame p pos out compiled r current request) :=
  ⟨NativeLargeParentMailbox.updated p pos out r (directory_ r) (compiled.writes r)
    request (current.physical.slots.read r) current.physical.mail current.minima valid.1,
    NativeLargeResidentDirectory.conserved directory_ current.physical ⟨r,request⟩ valid.2⟩

private theorem fold_sound (r : R) (reqs : List (Request (directory_ r))) (current : S)
    (ok : Sound p pos out compiled current) : Sound p pos out compiled (reqs.foldl (frame p pos out compiled r) current) := by
  induction reqs generalizing current with
  | nil => exact ok
  | cons f fs ih => exact ih _ (frame_sound p pos out compiled r current f ok)

theorem visit_sound {tag : Option ℝ} (parent : Parent tag) (copy : LocalCopies.Copy n) (current : S)
    (ok : Sound p pos out compiled current) : Sound p pos out compiled (visit p pos out compiled parent copy current) :=
  fold_sound p pos out compiled _ _ _ ok

theorem emitted (current : S) (ok : Sound p pos out compiled current) : current.physical.outputs≤32*m+16*n := by
  rw [←ok.2]
  exact (Finset.sum_le_sum (fun r _ => NativeLargeResidentDirectory.stock (directory_ r) (current.physical.slots.read r))).trans
    compiled.bound

end UndirectedSSSP.NativeLargeParentDispatch
