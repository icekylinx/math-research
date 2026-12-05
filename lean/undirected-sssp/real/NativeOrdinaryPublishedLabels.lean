import NativeOrdinaryReadingRetention

/-! Exact original output whenever the actual physical run observes a
shortest original label. The occurrence can be inside a fresh left split,
a resumed child, or its retiring visit. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPublishedLabels
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedSweep (Shared Memo)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryOutputAgenda (Runtime plans initial visit labels)
open NativeOrdinaryWorldSweep (Acc)
open NativeOrdinaryWorldCalls (Call)
open NativeOrdinaryOriginalBook (Book)
set_option quotPrecheck false
set_option maxHeartbeats 2200000
variable {n m h : Nat} (P : Input n m h)
local notation "K" => (rows P).length
local notation "I" => Fin K
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "W" => Shared P×Book P
local notation "tick" => visit P (plans P) (offsets P)
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "d" => NativeOrdinaryOutputSweep.driver P
local notation "direct" => NativeOrdinaryOriginalReadings.readings P
local notation "first" => initial P (plans P)

def prefix_ (taken : List (A×Nat)) := taken.foldl (fun st z => tick z.1 z.2 st) first

def calls (r : NativeBranchPieceCalendars.Packet P) (saved : r∈rows P) (j : Nat)
    (cache : NativeOrdinaryDistributedSweep.Cache P r saved) (w : W) :=
  NativeOrdinaryWorldCalls.sweep (d r saved j) cache.items ⟨w,cache.opened,[],0,0,0,0⟩

def Seen (x : Fin n) (p : ℝ≥0) : Prop :=
  ∃ (taken : List (A×Nat)) (a : A) (k : I) (tail : List (A×Nat)),taken++(a,k.val)::tail=queue ∧
    let r := entry P k
    let j := a.val-(offsets P).get k
    let st := prefix_ P taken
    ∃c∈calls P r (registered P k) j (st.caches.read k) st.shared,
      (x,p)∈direct r (registered P k) c.memo.1 j c.memo.2 c.before.1.mail

private theorem one (a : A) (slot : Nat) (st : Runtime P) (x : Fin n) :
    (tick a slot st).shared.2.labels.get x≤st.shared.2.labels.get x := by
  unfold visit
  split
  next ok =>
    let k : I := ⟨slot,ok⟩
    let r := entry P k
    let j := a.val-(offsets P).get k
    let cache := st.caches.read k
    have code : (plans P).read k=NativeOrdinaryOutputSweep.compile P r (registered P k) :=
      NativeOrdinaryWorldBanks.prepared _ k
    dsimp only
    rw [show ((plans P).read ⟨slot,ok⟩)=_ from code]
    let begin_ : Acc W (Memo P r (registered P k)) (NativeBranchPieceAccess.height P r.1) r.2.tail.length :=
      ⟨st.shared,cache.opened,[],0,0,0,0⟩
    exact NativeOrdinaryOutputSweep.decreasing P r (registered P k) j cache.items begin_ x
  next => exact le_rfl

private theorem afterList (xs : List (A×Nat)) (st : Runtime P) (x : Fin n) :
    (xs.foldl (fun t z => tick z.1 z.2 t) st).shared.2.labels.get x≤st.shared.2.labels.get x := by
  induction xs generalizing st with
  | nil => exact le_rfl
  | cons z zs ih => exact (ih (tick z.1 z.2 st)).trans (one P z.1 z.2 st x)

private theorem observed (packet : NativeBranchPieceCalendars.Packet P) (saved : packet∈rows P)
    (j : Nat) (cache : NativeOrdinaryDistributedSweep.Cache P packet saved) (w : W)
    (c : NativeOrdinaryWorldCalls.Call W (Memo P packet saved) packet.2.tail.length)
    (listed : c∈calls P packet saved j cache w) (x : Fin n) (p : ℝ≥0)
    (read : (x,p)∈direct packet saved c.memo.1 j c.memo.2 c.before.1.mail) :
    ((NativeOrdinaryOutputSweep.compile P packet saved).tick j cache w).2.2.labels.get x≤p := by
  let driven := d packet saved j
  let start : Acc W (Memo P packet saved) (NativeBranchPieceAccess.height P packet.1) packet.2.tail.length :=
    ⟨w,cache.opened,[],0,0,0,0⟩
  let price := fun world : W => world.2.labels.get x
  have keep := NativeOrdinaryReadingRetention.swept driven price (fun _ _ _ => le_rfl)
    (fun i m state => NativeOrdinaryOutputSweep.preserved P packet saved j i m state x)
    cache.items start c listed
  change price (NativeOrdinaryWorldSweep.sweep driven cache.items start).state≤price ((driven.visit c.index c.memo c.before).1) at keep
  change price (NativeOrdinaryWorldSweep.sweep driven cache.items start).state≤p
  exact le_trans keep (NativeOrdinaryOutputSweep.received P packet saved j c.index c.memo c.before x p read)

theorem retained (x : Fin n) (p : ℝ≥0) (seen : Seen P x p) : (labels P).get x≤p := by
  obtain ⟨taken,a,k,tail,stream,c,selected,read⟩ := seen
  let r := entry P k
  let j := a.val-(offsets P).get k
  let st := prefix_ P taken
  let cache := st.caches.read k
  have step : (tick a k.val st).shared.2.labels.get x≤p := by
    have code : (plans P).read k=NativeOrdinaryOutputSweep.compile P r (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    unfold visit
    rw [dite_eq_left k.isLt]
    dsimp only
    rw [show ((plans P).read ⟨k.val,k.isLt⟩)=_ from code]
    exact observed P r (registered P k) j cache st.shared c selected x p read
  have finish := (afterList P tail (tick a k.val st) x).trans step
  unfold labels NativeOrdinaryOutputAgenda.run
  rw [NativeOrdinaryTicketDispatch.fold,←stream,List.foldl_append,List.foldl_cons]
  exact finish

theorem exact (x : Fin n) (seen : Seen P x (NativeBranchDispatch.distance P x)) :
    (labels P).get x=NativeBranchDispatch.distance P x :=
  le_antisymm (retained P x _ seen) (NativeOrdinaryOutputAgenda.brackets P x).1

end UndirectedSSSP.NativeOrdinaryPublishedLabels
