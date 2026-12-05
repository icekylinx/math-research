import NativeOrdinaryWorldEffects
import NativeCappedFenceSweep
import NativeCappedPartitionStep

/-! The real packet fold preserves the physical register bank represented by each piece. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryRepresentedBanks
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


def Represents (a : NativeBranchPieces.Piece P) (s : Physical P a) := ∃mask,
  NativeCappedFenceSweep.Bank (NativeBranchPieceAccess.handles P a) s mask

def Formed (bins : Banks P) := ∀a,Represents P a (bins.read a)

private theorem write (bins : Banks P) (a : NativeBranchPieces.Piece P) (s : Physical P a)
    (updated : Represents P a s) (old : Formed P bins) : Formed P (bins.write a s) := by
  intro b
  by_cases same : a=b
  · subst b
    rwa [NativeOrdinaryWorldBanks.written]
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ same]
    exact old b

theorem offered (z : NativeOrdinaryMailbox.Deposit P) (bins : Banks P) (old : Formed P bins) :
    Formed P (NativeOrdinaryWorldBanks.offer P z bins) := by
  intro a
  by_cases same : NativeBranchPieces.piece P z.head=a
  · subst a
    rw [NativeOrdinaryWorldBanks.decreased]
    obtain ⟨mask,valid⟩ := old (NativeBranchPieces.piece P z.head)
    exact ⟨mask,NativeColdOffers.current _ _ _ valid.1 valid.2⟩
  · rw [NativeOrdinaryWorldBanks.apart _ _ _ _ same]
    exact old _

theorem deposits (xs : List (NativeOrdinaryMailbox.Deposit P)) (bins : Banks P) (old : Formed P bins) :
    Formed P (xs.foldl (fun b z => NativeOrdinaryWorldBanks.offer P z b) bins) := by
  induction xs generalizing bins with
  | nil => exact old
  | cons z xs ih => exact ih _ (offered P z _ old)

theorem divided (r : Packet P) (bins : Banks P) (old : Formed P bins) :
    Formed P (NativeOrdinaryWorldBanks.divide P (NativeBranchPieceAccess.region P) bins r) := by
  let area := NativeOrdinaryWorldBanks.scope P (NativeBranchPieceAccess.region P) r
  obtain ⟨mask,good⟩ := old r.1
  exact write P bins r.1 _ ⟨NativeColdIntervals.after mask area,
    NativeColdIntervals.actual good.1 good.2 area⟩ old

theorem boot : Formed P (NativeOrdinaryDistributedSweep.boot P).banks := by
  apply deposits P
  have mounted : Formed P (NativeOrdinaryWorldBanks.mounted P) := by
    intro a
    rw [NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared]
    exact ⟨fun _ => False,(NativeColdPhysical.first _ _).2⟩
  have fold (rs : List (Packet P)) (bins : Banks P) (old : Formed P bins) :
      Formed P (rs.foldl (NativeOrdinaryWorldBanks.divide P (NativeBranchPieceAccess.region P)) bins) := by
    induction rs generalizing bins with
    | nil => exact old
    | cons row_ rs ih => exact ih _ (divided P row_ bins old)
  exact fold _ _ mounted

variable (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved

theorem probe (j : Nat) (scope : NativeColdIntervals.Range (NativeBranchPieceAccess.height P r.1))
    (tags : Vector Bool (r.2.tail.length+1)) (s : Shared P) (old : Formed P s.banks) :
    Formed P ((d j).probe scope tags s).1.banks := by
  have installed : (plan).slots=NativeBranchPieceAccess.handles P r.1 :=
    NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) r.1
  obtain ⟨mask,valid⟩ := old r.1
  rw [←installed] at valid
  have stepped := NativeCappedPartitionStep.formed (plan).slots #[] (plan).gaps (plan).child
    (frame j) scope tags (s.banks.read r.1) valid.1 valid.2
  apply write P _ r.1 _ _ old
  unfold Represents
  rw [←installed]
  exact ⟨_,stepped⟩

theorem visit (j : Nat) (i : Fin (r.2.tail.length+1)) (mem : Memo P r saved) (s : Shared P) (old : Formed P s.banks) :
    Formed P ((d j).visit i mem s).1.banks := deposits P _ _ old

theorem tick (j : Nat) (cache : Cache P r saved) (world : Shared P) (old : Formed P world.banks) :
    Formed P (((op).tick j cache world).2.banks) := by
  let rel := fun (a b : Shared P) => Formed P a.banks → Formed P b.banks
  let acc : Acc (Shared P) (Memo P r saved) (NativeBranchPieceAccess.height P r.1) _ :=
    ⟨world,cache.opened,[],0,0,0,0⟩
  let done_ := sweep (d j) cache.items acc
  have across : rel world done_.state := NativeOrdinaryWorldEffects.swept (d j) rel (fun _ => id)
    (fun u v => v ∘ u) (probe P r saved j) (visit P r saved j) cache.items acc
  let bins := done_.state.banks
  let paid := NativeColdProgram.fee (bins.read r.1)
    (1+cache.items.length+done_.served+done_.reverse.reverse.length)
  exact write P bins r.1 paid ((across old) r.1) (across old)

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "one" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "st" => NativeOrdinaryDistributedHistory.execute P

theorem ticket (a : A) (t : Nat) (state : Runtime P) (old : Formed P state.shared.banks) :
    Formed P (one a t state).shared.banks := by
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

theorem current (seen : List (A×Nat)) : Formed P (st seen).shared.banks := by
  induction seen using List.reverseRecOn with
  | nil => exact boot P
  | append_singleton xs z ih =>
    rcases z with ⟨a,t⟩
    simpa only [NativeOrdinaryDistributedHistory.execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
      using ticket P a t (st xs) ih

end UndirectedSSSP.NativeOrdinaryRepresentedBanks
