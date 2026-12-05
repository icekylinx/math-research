import NativeOrdinaryColdObstruction

/-! Resolve a funded original site to its physical child interval and
bound every ordinary selected pivot in its due cell by the stored key.
The cap-forcing cell starts exactly at the cap, strictly after this one. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFundedCells
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows sites horizon)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeBranchDispatch (distance atom)
open NativeBranchPieceBanks (contents indices)
open NativeOrdinaryPieceLayout (block)
open NativeColdIntervals (Range Includes)
open NativeCappedFenceSweep (Bank)
open NativeCappedPartitionStep (Idle)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "saved" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "H" => NativeBranchPieceAccess.height P (r).1
local notation "C" => Fin ((r).2.tail.length+1)
local notation "f" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "rep" => fun (c : C) => (NativeBranchPieceChildren.anchors P r).get c
local notation "geo" => NativeBranchCalendarGeometry.ofInput P

theorem address (i : C) (y : Fin n) (own : atom P y=atom P (rep i)) :
    let x := NativeSplitRuns.handle (indices P (r).1 y)
    (plan).slots.names.get x=some y ∧ Includes ((plan).child.bounds.get i) x := by
  let seeds := (r).2.sites
  let b := block P (rep i)
  have hi : i.val<seeds.length := i.isLt
  have belongs : y∈b := (NativeBareComponents.group_at ..).mpr own
  obtain ⟨l,t,splitY⟩ := List.append_of_mem belongs
  obtain ⟨left,right,all⟩ := NativeOrdinaryPieceLayout.contiguous P r saved
  let a := left++(seeds.take i.val).flatMap (block P)
  let z := (seeds.drop (i.val+1)).flatMap (block P)++right
  have parts : seeds=seeds.take i.val++rep i::seeds.drop (i.val+1) :=
    (List.take_append_drop i.val seeds).symm.trans (congrArg (seeds.take i.val++·) (List.drop_eq_getElem_cons hi))
  have stored : (contents P).get (r).1=a++b++z := by
    rw [all]
    change left++seeds.flatMap (block P)++right=_
    conv_lhs => rw [parts]
    simp [a,z,b,List.flatMap_append,List.append_assoc]
  have known : (contents P).get (r).1=(a++l)++y::(t++z) := by
    rw [stored,splitY]
    simp only [List.append_assoc,List.cons_append]
  have pos := NativeOrdinaryPieceLayout.position P r (a++l) (t++z) y known
  have bounds := NativeOrdinaryPieceBands.extent P r (rep i) a z stored
  have eq : (plan).child.bounds.get i=NativeBranchPieceAccess.region P (r).1 (rep i) := Vector.getElem_map _ i.isLt
  rw [←eq] at bounds
  have low := bounds.1
  have high := bounds.2
  change ((plan).child.bounds.get i).last.val+1=a.length+b.length at high
  rw [splitY,List.length_append,List.length_cons] at high
  have path : NativeBranchPieces.piece P y=(r).1 := by
    have listed : rep i∈seeds := List.get_mem seeds (⟨i.val,hi⟩ : Fin seeds.length)
    exact (NativeBranchPieces.atomic P own).trans (congrArg Prod.fst ((NativeBranchPieceCalendars.members P saved _).mp listed).2.1)
  refine ⟨NativeOrdinaryFinalProbe.name P k y path,?_⟩
  change ((plan).child.bounds.get i).first.val≤(indices P (r).1 y).val ∧
    (indices P (r).1 y).val≤((plan).child.bounds.get i).last.val
  rw [pos,List.length_append]
  omega

theorem regular (j : Nat) (y : Fin n) (listed : y∈sites P r) (due : (f j).slice.Contains (distance P y:ℝ)) :
    NativeColdForce.finalCell (f j)=false := by
  classical
  let ticks := NativeBranchPayments.count geo (horizon P r)
  have last := NativeOrdinaryExteriorHistory.endTime P r saved
  change ((ticks-1:Nat):ℝ)*(plan).width=(plan).cap at last
  have stop := NativeOrdinaryHandlePrices.cap P r saved y listed
  have cell := (NativeBranchPieceScan.contains plan _ _).mp due
  have less : j<ticks-1 := by
    by_contra! reverse
    have le : ((ticks-1:Nat):ℝ)≤(j:ℝ) := by exact_mod_cast reverse
    exact (not_le_of_gt stop) (last.symm.le.trans ((mul_le_mul_of_nonneg_right le (plan).positive.le).trans cell.1))
  have room : (j:ℝ)+1≤((ticks-1:Nat):ℝ) := by exact_mod_cast less
  have ends := mul_le_mul_of_nonneg_right room (plan).positive.le
  rw [add_mul,one_mul,last] at ends
  have excluded : ¬(f j).slice.Contains (f j).cap := by
    intro hit
    exact (not_lt_of_ge ends) ((NativeBranchPieceScan.contains plan _ _).mp hit).2.1
  simp [NativeColdForce.finalCell,excluded]

theorem selected (j : Nat) (range : Range H) (bits : Vector Bool ((r).2.tail.length+1))
    (s : NativeOrdinaryWorldBanks.Physical P (r).1) (mask : NativeSplitBlocks.Index H→Prop)
    (bank : Bank (plan).slots s mask) (idle : Idle mask range) (y : Fin n) (listed : y∈sites P r)
    (due : (f j).slice.Contains (distance P y:ℝ)) (x : NativeSplitBlocks.Index H)
    (named : (plan).slots.names.get x=some y) (inside : Includes range x) (funded : s.store.machine.key y≤(distance P y:ℝ))
    (p : NativeColdPivot.Pivot (Fin n) H (r).2.tail.length)
    (selected_ : (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (f j) range bits s).pivot=some p) :
    p.key≤(distance P y:ℝ) := by
  let got := (NativeSplitBank.query 3 H s.store.bank range.first range.last).state
  have normal : (NativeColdPivot.step (plan).slots (plan).gaps (plan).child (f j) range bits s).pivot=some p := by
    rw [NativeColdForce.chosen,regular P k j y listed due] at selected_
    simpa using selected_
  rw [NativeColdOrder.selected] at normal
  have price := (NativeColdPivot.found (plan).slots (plan).child (f j) range bits s got normal).2.2.1
  have best := (NativeColdOffers.least bank.1 bank.2 range.first range.last idle).2.2 x inside
  change got.2≤NativeColdOffers.raw s.store.machine.key ((plan).slots.names.get x) at best
  rw [price,named] at best
  exact (WithTop.coe_le_coe.mp best).trans funded

end UndirectedSSSP.NativeOrdinaryFundedCells
