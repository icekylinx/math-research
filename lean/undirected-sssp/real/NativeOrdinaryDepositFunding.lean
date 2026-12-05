import NativeOrdinaryMailPositions
import NativeOrdinaryReadingRetention

/-! A physical deposit funds its original head through every later probe, frame
fee and ticket. Subtracting the stable reached baseline lets the intermediate
callback certificate transfer without a per-query scan. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDepositFunding
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryDistributedSweep (Shared Memo)
open NativeOrdinaryOriginalBook (Book)
open NativeOrdinaryOutputAgenda (Runtime)
open NativeOrdinaryMailbox (Bank Deposit)
open NativeOrdinaryMailboxTrace (Trace)
open NativeOrdinaryPendingDeposits (Waiting)
open NativeBranchDispatch (atom)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h)
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "W" => Shared P×Book P
local notation "r" => entry P
local notation "ok" => registered P
local notation "C" => fun k : I => NativeOrdinaryWorldCalls.Call W (Memo P (r k) (ok k)) (r k).2.tail.length

open NativeOrdinaryMailAgenda (Event events segment owner before issued)
local notation "j" => fun (a : A) (k : I) => a.val-(offsets P).get k
local notation "step" => NativeOrdinaryOutputAgenda.visit P (NativeOrdinaryOutputAgenda.plans P) (offsets P)
local notation "st" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "called" => fun (a : A) (k : I) (s : Runtime P) => NativeOrdinaryPublishedLabels.calls P
  (r k) (ok k) (j a k) (s.caches.read k) s.shared

open NativeOrdinaryWorldBanks (Banks)
open NativeOrdinaryWorldEffects (Drops)
open NativeBranchPieces (piece)
local notation "fold_" => fun ds banks => List.foldl (fun st z => NativeOrdinaryWorldBanks.offer P z st) banks ds

def excess (banks : Banks P) (y : Fin n) : ℝ :=
  let machine := (banks.read (piece P y)).store.machine
  machine.key y-max (machine.reached y) 0

theorem cheaper (u v : Banks P) (drop : Drops P u v) (y : Fin n) : excess P v y≤excess P u y := by
  unfold excess
  rw [(drop (piece P y)).reached]
  exact sub_le_sub_right ((drop (piece P y)).keys y) _

theorem one (banks : Banks P) (letter : Deposit P) : excess P (NativeOrdinaryWorldBanks.offer P letter banks) letter.head≤(letter.price:ℝ) := by
  let a := piece P letter.head
  let slots := NativeBranchPieceAccess.handles P a
  let y := letter.head
  let machine := (banks.read a).store.machine
  let b := NativeOrdinaryWorldBanks.offer P letter banks
  have le : (b.read a).store.machine.key y≤max (machine.reached y) (max 0 (letter.price:ℝ)) := by
    change ((NativeOrdinaryWorldBanks.offer P letter banks).read (piece P letter.head)).store.machine.key letter.head≤_
    rw [NativeOrdinaryWorldBanks.decreased]
    simp only [NativeOrdinaryService.offer,NativeColdOffers.machine,WindowExhaustion.update,ite_true]
    exact min_le_right _ _
  have same := (NativeOrdinaryWorldEffects.mail P letter banks a).reached
  change (b.read a).store.machine.key y-max ((b.read a).store.machine.reached y) 0≤(letter.price:ℝ)
  rw [same]
  apply sub_le_iff_le_add.mpr
  apply le.trans le
  have pos : 0≤(letter.price:ℝ) := letter.price.coe_nonneg
  rw [max_eq_right pos]
  exact max_le (le_trans (le_max_left _ _) (le_add_of_nonneg_left pos))
    (le_add_of_nonneg_right (le_max_right _ _))

theorem batch (ds : List (Deposit P)) (banks : Banks P) (letter : Deposit P) (mem : letter∈ds) :
    excess P (fold_ ds banks) letter.head≤(letter.price:ℝ) := by
  obtain ⟨ls,rs,order⟩ := List.append_of_mem mem
  rw [order,List.foldl_append,List.foldl_cons]
  exact (cheaper P _ _ (NativeOrdinaryWorldEffects.deposits P rs _) letter.head).trans (one P _ letter)

theorem ticket (a : A) (k : I) (s : Runtime P) (c : C k) (mem : c∈called a k s) (letter : Deposit P)
    (sent : letter∈NativeOrdinaryMailAgenda.issued P ⟨a,k,c⟩) :
    excess P (step a k.val s).shared.1.banks letter.head≤(letter.price:ℝ) := by
  let now := j a k
  let drv := NativeOrdinaryOutputSweep.driver P (r k) (ok k) now
  let cache := s.caches.read k
  let start : NativeOrdinaryWorldSweep.Acc W (Memo P (r k) (ok k)) (NativeBranchPieceAccess.height P (r k).1) (r k).2.tail.length :=
    ⟨s.shared,cache.opened,[],0,0,0,0⟩
  let stop := NativeOrdinaryWorldSweep.sweep drv cache.items start
  let price := fun w : W => excess P w.1.banks letter.head
  have keep := NativeOrdinaryReadingRetention.swept drv price
    (fun range flags w => cheaper P _ _ (NativeOrdinaryWorldEffects.probed P (r k) (ok k) now range flags w.1) letter.head)
    (fun _ m w => cheaper P _ _ (NativeOrdinaryWorldEffects.deposits P _ _) letter.head)
    cache.items start c mem
  have paid : price ((drv.visit c.index c.memo c.before).1)≤(letter.price:ℝ) := batch P _ _ letter sent
  let old := stop.state.1.banks
  let area := (r k).1
  let last := NativeColdProgram.fee (old.read area) (1+cache.items.length+stop.served+stop.reverse.reverse.length)
  have admin := NativeOrdinaryWorldEffects.write P old area last ⟨fun _ => le_rfl,rfl⟩
  have found : (NativeOrdinaryOutputAgenda.plans P).read k=NativeOrdinaryOutputSweep.compile P (r k) (ok k) :=
    NativeOrdinaryWorldBanks.prepared _ k
  dsimp only [NativeOrdinaryOutputAgenda.visit,dite_eq_left k.isLt]
  rw [found]
  exact (cheaper P old _ admin letter.head).trans (keep.trans paid)

theorem later (past mid : List (A×Nat)) (a : A) (k : I) (c : C k) (mem : c∈called a k (st past))
    (letter : Deposit P) (sent : letter∈NativeOrdinaryMailAgenda.issued P ⟨a,k,c⟩) :
    let world := (NativeOrdinaryDistributedHistory.execute P (past++(a,k.val)::mid)).shared
    (world.banks.read (piece P letter.head)).store.machine.key letter.head≤(letter.price:ℝ) := by
  let earlier := past++[(a,k.val)]
  let xs := past++(a,k.val)::mid
  let run := NativeOrdinaryDistributedHistory.execute P
  have first := ticket P a k (st past) c mem letter sent
  rw [←NativeOrdinaryMailPositions.snoc P past a k.val] at first
  have base : excess P (run earlier).shared.banks letter.head≤(letter.price:ℝ) := by
    rw [←NativeOrdinaryRetirementOrder.prefix P earlier];exact first
  have join : xs=earlier++mid := by simp [earlier,xs,List.append_assoc]
  have movement : Drops P (run earlier).shared.banks (run xs).shared.banks := by
    rw [join]
    unfold NativeOrdinaryDistributedHistory.execute
    rw [List.foldl_append]
    exact NativeOrdinaryWorldEffects.prefix_ P mid _
  have cheap := (cheaper P _ _ movement letter.head).trans base
  have zero := (NativeOrdinaryWorldEffects.reached P xs (piece P letter.head) letter.head).1
  unfold excess at cheap
  rw [zero,max_self,sub_zero] at cheap
  exact cheap

end UndirectedSSSP.NativeOrdinaryDepositFunding
