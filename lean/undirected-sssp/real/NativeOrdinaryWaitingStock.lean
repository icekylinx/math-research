import NativeOrdinaryWaitingDebits
import NativeBranchOpeningBudget

/-! The initial normalized waiting balances of the actual packets sum to
a linear quantity. Their endpoint rent is paid by the literal SCC ticket
volume and their remaining neighbor bank by the disjoint opening budget. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWaitingStock
open scoped NNReal BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryDistributedAgenda (entry registered plans)
open NativeOrdinaryDistributedWaiting (balance)
open NativeCappedWaitingPotential (atCap total value unit)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "geom" => NativeBranchCalendarGeometry.ofInput P
local notation "ticks" => NativeBranchPayments.count geom (horizon P r)
local notation "B" => NativeOrdinaryPieceGeometry.bands P r saved
local notation "I" => Fin (rows P).length
local notation "start" => NativeOrdinaryDistributedAgenda.initial P (plans P)
local notation "code" => NativeOrdinaryDistributedSweep.compile P r saved

theorem price : (NativeBranchOpeningBudget.unit P r:ℝ)=(plan).width := by
  let i : Fin (r.2.tail.length+1) := 0
  let v := (NativeBranchPieceChildren.anchors P r).get i
  have atV : v∈r.2.sites := List.mem_iff_get.mpr ⟨i,rfl⟩
  have eq := (NativeBranchOpeningBudget.scale P saved v atV).1
  rw [←eq,←NativeOrdinaryPacketService.child_width P r saved i]
  rfl

private theorem capped {w cap a b : ℝ} {k : Nat} (wk : 0<w) (positive : 0<k) (limit : ((k-1:Nat):ℝ)*w=cap)
    (bound : a≤cap) : max 0 (min a b+w-0)≤(k:ℝ)*w := by
  apply max_le (mul_nonneg (Nat.cast_nonneg _) wk.le)
  rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one,sub_mul,one_mul] at limit
  linarith only [min_le_left a b,limit,bound]

theorem packet (s : NativeOrdinaryDistributedSweep.Shared P) :
    balance P r saved 0 (code).fresh s/(plan).width≤ticks+NativeBranchOpeningBudget.credit P r := by
  let t := NativeOrdinaryExteriorHistory.frame P r saved 0
  let keys := atCap t (NativeOrdinaryWorldReplay.view P r s)
  have bound (i) : keys ((plan).gaps.anchor.get i)≤(plan).cap := min_le_right ..
  have cap := NativeOrdinaryExteriorHistory.endTime P r saved
  have width := (plan).positive
  have zero : 0<ticks := by unfold NativeBranchPayments.count;omega
  have span : (B).span 0 (Fin.last r.2.tail.length) (Nat.zero_le _ )=(plan).range := NativeCappedBands.full B
  have cc : total B (plan).gaps keys (plan).width 0 (code).fresh.items≤(ticks:ℝ)*(plan).width := by
    change total B (plan).gaps keys (plan).width 0 [.cold (M:=NativeOrdinaryDistributedSweep.Memo P r saved) (plan).range]≤_
    unfold total
    have init := NativeCappedWaitingPotential.span (M:=NativeOrdinaryDistributedSweep.Memo P r saved) B (plan).gaps keys (plan).width 0 0 (Fin.last r.2.tail.length) (Nat.zero_le _)
    rw [span] at init
    rw [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,init]
    exact capped width zero cap (bound _)
  have now : t.nominal=0 := by change (0:ℝ)*_=0;exact zero_mul _
  have stocked : NativeBranchOpeningBudget.credit P r=
      NativeGapRelease.bank (plan).gaps (plan).width (code).fresh.opened/(plan).width := by
    unfold NativeBranchOpeningBudget.credit;rw [price P r saved];rfl
  unfold balance
  change (total B (plan).gaps keys (plan).width t.nominal (code).fresh.items+_)/_≤_
  rw [now,stocked,add_div]
  exact add_le_add ((div_le_iff₀ width).mpr cc) le_rfl

private theorem listSum {Y : Type} [AddCommMonoid Y] (xs : List X) (f : X→Y) : (∑i : Fin xs.length,f (xs.get i))=(xs.map f).sum := by
  let g (i : Fin xs.length) := f (xs.get i)
  have eq : ((List.finRange _).map g).sum=∑i,g i := by rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  change (∑i,g i)=_
  rw [←eq,List.finRange,List.map_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

theorem total_stock : (∑i : I, balance P (entry P i) (registered P i) 0 ((start).caches.read i) (start).shared/
    (NativeBranchPieceScan.compile P (entry P i) (registered P i)).width)≤841*(n:ℝ) := by
  let size := fun r : Packet P => NativeBranchPayments.count geom (horizon P r)
  have one (i : I) : balance P (entry P i) (registered P i) 0 ((start).caches.read i) (start).shared/
      (NativeBranchPieceScan.compile P (entry P i) (registered P i)).width≤(size (entry P i):ℝ)+NativeBranchOpeningBudget.credit P (entry P i) := by
    rw [show (start).caches.read i=((plans P).read i).fresh from NativeOrdinaryWorldBanks.prepared _ i,
      show (plans P).read i=NativeOrdinaryDistributedSweep.compile P (entry P i) (registered P i) from NativeOrdinaryWorldBanks.prepared _ i]
    exact packet P _ _ _
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun (i : I) _ => one i)
  rw [Finset.sum_add_distrib] at all
  have cells : (∑i : I,(size (entry P i):ℝ))≤321*(n:ℝ) := by
    rw [←Nat.cast_sum]
    have sum : (∑i : I,size (entry P i))=((rows P).map size).sum := by
      exact listSum (rows P) size
    rw [sum]
    exact_mod_cast NativeBranchPieceEvents.total P
  have credit : (∑i : I,NativeBranchOpeningBudget.credit P (entry P i))≤520*(n:ℝ) :=
    (listSum (rows P) (NativeBranchOpeningBudget.credit P)).le.trans (NativeBranchOpeningBudget.total P)
  exact all.trans (by linarith)

end UndirectedSSSP.NativeOrdinaryWaitingStock
