import NativeOrdinaryOutputSweep
import NativeOrdinaryHandlePrices

/-! An actual exterior envelope persists in the receive bank until the callback servicing its target atom consumes it. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPendingDeposits
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeOrdinaryMailbox (Bank Deposit Routed)
open NativeOrdinaryDistributedSweep (Shared Memo)
open NativeOrdinaryOriginalBook (Book)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m h : Nat} (P : Input n m h)
variable (letter : Deposit P)
def Waiting (s : Bank P) := letter∈s.get (atom P letter.head)

theorem put (s : Bank P) (d : Deposit P) (prior : Waiting P letter s ∨ d=letter) :
    Waiting P letter (NativeOrdinaryMailbox.put P d s) := by
  change letter∈(s.set (atom P d.head) (d::s.get (atom P d.head)))[(atom P letter.head).val]
  rw [Vector.getElem_set]
  split
  next eq =>
    rcases prior with prev|rfl
    · have same : atom P d.head=atom P letter.head := Fin.ext eq
      rw [same]
      exact List.mem_cons_of_mem _ prev
    · exact List.mem_cons_self
  next different =>
    rcases prior with prev|rfl
    · exact prev
    · exact False.elim (different rfl)

theorem scatter (ds : List (Deposit P)) (s : Bank P) (prior : Waiting P letter s ∨ letter∈ds) :
    Waiting P letter (NativeOrdinaryMailbox.scatter P ds s) := by
  induction ds generalizing s with
  | nil => exact prior.elim id (fun h => by cases h)
  | cons z zs ih =>
    apply ih (NativeOrdinaryMailbox.put P z s)
    rcases prior with stored|listed
    · exact .inl (put P letter _ _ (.inl stored))
    · rcases List.mem_cons.mp listed with eq|known
      · exact .inl (put P letter _ _ (.inr eq.symm))
      · exact .inr known

variable (r : Packet P) (saved : r∈rows P)
local notation "W" => Shared P × Book P
local notation "M" => Memo P r saved
local notation "C" => Fin (r.2.tail.length+1)
local notation "who" => fun (mem : M) => atom P ((NativeBranchPieceChildren.anchors P r).get mem.1)
local notation "task" => NativeOrdinaryCallbackRuntime.install P r saved
local notation "d" => NativeOrdinaryOutputSweep.driver P r saved

theorem next (j : Nat) (i : C) (mem : M) (w : W) :
    (Waiting P letter w.1.mail.bank ∧ who mem≠atom P letter.head) ∨
        letter∈((task mem.1).call j mem.2 w.1.mail).2.2 →
    Waiting P letter (((d j).visit i mem w).1.1.mail.bank) := by
  intro input
  let raw := (task mem.1).call j mem.2 w.1.mail
  have same : (((d j).visit i mem w).1.1.mail.bank)=
      NativeOrdinaryMailbox.scatter P raw.2.2 (NativeOrdinaryMailbox.clear P (who mem) w.1.mail.bank) := by
    simp only [NativeOrdinaryOutputSweep.driver,NativeOrdinaryOnlineService.direct_at,raw,
      NativeOrdinaryCallbackRuntime.install,NativeOrdinaryCallbackRuntime.continuation]
  rw [same]
  apply scatter P letter
  rcases input with ⟨past,other⟩|new_
  · left
    change letter∈(NativeOrdinaryMailbox.clear P _ _).get _
    rw [NativeOrdinaryMailbox.preserved P _ _ _ other]
    exact past
  · exact .inr new_

theorem accepted (i : C) (box : NativeOrdinaryCallbackRuntime.Mail P) (floor : ℝ)
    (equal : atom P letter.head=atom P ((NativeBranchPieceChildren.anchors P r).get i))
    (waiting : Waiting P letter box.bank) :
    ∃z∈NativeOrdinaryMailbox.receive P r i box.bank box.law floor,
      z=NativeOrdinaryPacketService.receipt P r i equal letter.walk floor := by
  let child := atom P ((NativeBranchPieceChildren.anchors P r).get i)
  have at_ : letter∈box.bank.get child := by
    change letter∈box.bank.get (atom P letter.head) at waiting
    change letter∈box.bank.get (atom P ((NativeBranchPieceChildren.anchors P r).get i))
    rwa [←equal]
  let item : {b // b∈box.bank.get child} := ⟨letter,at_⟩
  exact ⟨_,List.mem_map.mpr ⟨item,List.mem_attach _ _,rfl⟩,rfl⟩

end UndirectedSSSP.NativeOrdinaryPendingDeposits
