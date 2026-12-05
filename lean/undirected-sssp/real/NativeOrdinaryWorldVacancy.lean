import NativeOrdinaryWorldEffects
import NativeOrdinaryFinishedSamples

/-! Exterior split-bank probes never retire their original site. Retirement
flags belong to each persistent local handle machine; the outer bank only
changes keys and split fences. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWorldVacancy
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared Cache Memo)
open NativeOrdinaryWorldBanks (Banks Physical)
open NativeOrdinaryWorldSweep (Driver Acc sweep)
open NativeOrdinaryDistributedAgenda (Runtime entry registered plans offsets)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 550000
variable {n m h : Nat} (P : Input n m h)

def Unused (bins : Banks P) := ∀piece x,(bins.read piece).store.machine.finished x=false

private theorem write (bins : Banks P) (piece : NativeBranchPieces.Piece P) (state : Physical P piece)
    (same : state.store.machine.finished=(bins.read piece).store.machine.finished) (old : Unused P bins) :
    Unused P (bins.write piece state) := by
  intro a x
  by_cases eq : piece=a
  · subst a;rw [NativeOrdinaryWorldBanks.written,same];exact old _ _
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ eq];exact old _ _

theorem offered (z : NativeOrdinaryMailbox.Deposit P) (bins : Banks P) (old : Unused P bins) :
    Unused P (NativeOrdinaryWorldBanks.offer P z bins) := by
  intro a x
  by_cases same : NativeBranchPieces.piece P z.head=a
  · subst a;rw [NativeOrdinaryWorldBanks.decreased,NativeOrdinaryFinishedSamples.offered];exact old _ _
  · rw [NativeOrdinaryWorldBanks.apart _ _ _ _ same];exact old _ _

theorem deposits (xs : List (NativeOrdinaryMailbox.Deposit P)) (bins : Banks P) (old : Unused P bins) :
    Unused P (xs.foldl (fun b z => NativeOrdinaryWorldBanks.offer P z b) bins) := by
  induction xs generalizing bins with
  | nil => exact old
  | cons z xs ih => exact ih _ (offered P z _ old)

theorem boot : Unused P (NativeOrdinaryDistributedSweep.boot P).banks := by
  apply deposits P
  intro a x
  rw [NativeOrdinaryWorldBanks.machine]
  simp only [NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared]
  rfl

variable (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved

theorem probe (j : Nat) (scope : NativeColdIntervals.Range (NativeBranchPieceAccess.height P r.1))
    (tags : Vector Bool (r.2.tail.length+1)) (s : Shared P) (old : Unused P s.banks) :
    Unused P ((d j).probe scope tags s).1.banks := by
  apply write P
  · exact (NativeCappedMarks.actual (plan).slots (plan).gaps (plan).child (frame j) #[] scope tags (s.banks.read r.1)).1
  · exact old

theorem visit (j : Nat) (i : Fin (r.2.tail.length+1)) (mem : Memo P r saved) (s : Shared P) (old : Unused P s.banks) :
    Unused P ((d j).visit i mem s).1.banks := deposits P _ _ old

theorem tick (j : Nat) (cache : Cache P r saved) (world : Shared P) (old : Unused P world.banks) :
    Unused P (((op).tick j cache world).2.banks) := by
  let rel := fun (a b : Shared P) => Unused P a.banks → Unused P b.banks
  let acc : Acc (Shared P) (Memo P r saved) (NativeBranchPieceAccess.height P r.1) _ :=
    ⟨world,cache.opened,[],0,0,0,0⟩
  let done_ := sweep (d j) cache.items acc
  have across : rel world done_.state := NativeOrdinaryWorldEffects.swept (d j) rel (fun _ => id)
    (fun u v => v ∘ u) (probe P r saved j) (visit P r saved j) cache.items acc
  let bins := done_.state.banks
  let paid := NativeColdProgram.fee (bins.read r.1)
    (1+cache.items.length+done_.served+done_.reverse.reverse.length)
  exact write P bins r.1 paid rfl (across old)

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "one" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "st" => NativeOrdinaryDistributedHistory.execute P

theorem ticket (a : A) (t : Nat) (state : Runtime P) (old : Unused P state.shared.banks) :
    Unused P (one a t state).shared.banks := by
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  next valid =>
    let k : I := ⟨t,valid⟩
    have code : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) :=
      NativeOrdinaryWorldBanks.prepared _ k
    dsimp only
    rw [code]
    exact tick P (entry P k) (registered P k) _ _ _ old
  next => exact old

theorem current (seen : List (A×Nat)) : Unused P (st seen).shared.banks := by
  induction seen using List.reverseRecOn with
  | nil => exact boot P
  | append_singleton xs z ih =>
    rcases z with ⟨a,t⟩
    simpa only [NativeOrdinaryDistributedHistory.execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
      using ticket P a t (st xs) ih

end UndirectedSSSP.NativeOrdinaryWorldVacancy
