import NativeOrdinaryFenceInitialization

/-! Real exterior probes, deposits and ticket continuations preserve the initially fenced packet. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFenceHistory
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



open NativeOrdinaryFenceInitialization (Boundary Tracked write)
variable (target : Packet P)
theorem offered (z : NativeOrdinaryMailbox.Deposit P) (bins : Banks P) (old : Tracked P target bins) :
    Tracked P target (NativeOrdinaryWorldBanks.offer P z bins) := by
  intro a
  by_cases same : NativeBranchPieces.piece P z.head=a
  · subst a
    rw [NativeOrdinaryWorldBanks.decreased]
    obtain ⟨mask,valid,barrier⟩ := old (NativeBranchPieces.piece P z.head)
    exact ⟨mask,NativeColdOffers.current _ _ _ valid.1 valid.2,barrier⟩
  · rw [NativeOrdinaryWorldBanks.apart _ _ _ _ same]
    exact old _

theorem deposits (xs : List (NativeOrdinaryMailbox.Deposit P)) (bins : Banks P) (old : Tracked P target bins) :
    Tracked P target (xs.foldl (fun b z => NativeOrdinaryWorldBanks.offer P z b) bins) := by
  induction xs generalizing bins with
  | nil => exact old
  | cons z xs ih => exact ih _ (offered P target z _ old)

theorem boot (listed : target∈rows P) : Tracked P target (NativeOrdinaryDistributedSweep.boot P).banks :=
  deposits P target _ _ (NativeOrdinaryFenceInitialization.initial P target listed)

variable (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved

theorem probe (j : Nat) (scope : NativeColdIntervals.Range (NativeBranchPieceAccess.height P r.1))
    (tags : Vector Bool (r.2.tail.length+1)) (s : Shared P) (old : Tracked P target s.banks) :
    Tracked P target ((d j).probe scope tags s).1.banks := by
  have installed : (plan).slots=NativeBranchPieceAccess.handles P r.1 :=
    NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) r.1
  obtain ⟨mask,valid,protected_⟩ := old r.1
  rw [←installed] at valid
  have stepped := NativeCappedPartitionStep.formed (plan).slots #[] (plan).gaps (plan).child
    (frame j) scope tags (s.banks.read r.1) valid.1 valid.2
  apply write P target _ r.1 _ _ old
  rw [←installed]
  exact ⟨_,stepped,fun eq => NativeOrdinaryPacketFences.masked _ _ (protected_ eq)⟩

theorem visit (j : Nat) (i : Fin (r.2.tail.length+1)) (mem : Memo P r saved) (s : Shared P) (old : Tracked P target s.banks) :
    Tracked P target ((d j).visit i mem s).1.banks := deposits P target _ _ old

theorem tick (j : Nat) (cache : Cache P r saved) (world : Shared P) (old : Tracked P target world.banks) :
    Tracked P target (((op).tick j cache world).2.banks) := by
  let rel := fun (a b : Shared P) => Tracked P target a.banks → Tracked P target b.banks
  let acc : Acc (Shared P) (Memo P r saved) (NativeBranchPieceAccess.height P r.1) _ :=
    ⟨world,cache.opened,[],0,0,0,0⟩
  let done_ := sweep (d j) cache.items acc
  have across : rel world done_.state := NativeOrdinaryWorldEffects.swept (d j) rel (fun _ => id)
    (fun u v => v ∘ u) (probe P target r saved j) (visit P target r saved j) cache.items acc
  let bins := done_.state.banks
  let paid := NativeColdProgram.fee (bins.read r.1)
    (1+cache.items.length+done_.served+done_.reverse.reverse.length)
  exact write P target bins r.1 paid ((across old) r.1) (across old)

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "one" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "st" => NativeOrdinaryDistributedHistory.execute P

theorem ticket (a : A) (t : Nat) (state : Runtime P) (old : Tracked P target state.shared.banks) :
    Tracked P target (one a t state).shared.banks := by
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  next valid =>
    let k : I := ⟨t,valid⟩
    have code : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) :=
      NativeOrdinaryWorldBanks.prepared _ k
    dsimp only
    rw [code]
    exact tick P target (entry P k) (registered P k) _ _ _ old
  next => exact old

theorem current (listed : target∈rows P) (seen : List (A×Nat)) : Tracked P target (st seen).shared.banks := by
  induction seen using List.reverseRecOn with
  | nil => exact boot P target listed
  | append_singleton xs z ih =>
    rcases z with ⟨a,t⟩
    simpa only [NativeOrdinaryDistributedHistory.execute,List.foldl_append,List.foldl_cons,List.foldl_nil]
      using ticket P target a t (st xs) ih

end UndirectedSSSP.NativeOrdinaryFenceHistory
