import NativeMountedInteriorCoverage
import NativeMountedExteriorInstall

/-! A skipped sequence of physical ports is charged only once. For each
actual crossing the largest intervening gate controls the fee of every
full-tape step it traverses. A second prefix table certifies the total. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedInteriorCharges
open scoped NNReal
open NativeMixedItineraryMetric (Table amount)
set_option maxHeartbeats 650000
variable {k : Nat} {fees : Vector ℝ≥0 k}

private theorem slopes (f : Fin (k+1)→ℝ) (a b : Fin (k+1)) (le : a≤b)
    (inc : ∀i : Fin k,a.val≤i.val→i.val<b.val→f i.castSucc≤f i.succ) : f a≤f b := by
  induction b using Fin.induction with
  | zero =>
    have eq : a=0 := Fin.ext (Nat.eq_zero_of_le_zero le)
    exact eq ▸ le_rfl
  | succ i ih =>
    by_cases eq : a=i.succ
    · exact eq ▸ le_rfl
    · have earlier : a.val≤i.val := by
        have less := lt_of_le_of_ne le eq
        exact Nat.le_of_lt_succ less
      exact (ih earlier (fun j left right => inc j left (Nat.lt_succ_of_lt right))).trans
        (inc i earlier (Nat.lt_succ_self _))

theorem increasing (t : Table fees) {a b : Fin (k+1)} (le : a≤b) :
    t.values.get a≤t.values.get b :=
  slopes _ _ _ le (fun i _ _ => (t.step i).symm ▸ le_add_of_nonneg_right (fees.get i).coe_nonneg)

def rates (unit : Fin k→ℝ≥0) := Vector.ofFn (fun i => fees.get i/unit i)

def ceiling (unit : Fin k→ℝ≥0) (a b : Fin (k+1)) :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => a.val≤i.val ∧ i.val<b.val)).sup unit

theorem covers (unit : Fin k→ℝ≥0) (a b : Fin (k+1)) (i : Fin k)
    (left : a.val≤i.val) (right : i.val<b.val) : unit i≤ceiling unit a b :=
  Finset.le_sup (f:=unit) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,left,right⟩)

variable (t : Table fees) (unit : Fin k→ℝ≥0) (pos : ∀i,0<unit i)
local notation "W" => NativeMixedItineraryMetric.build (rates (fees:=fees) unit)

include pos in
theorem interval (a b : Fin (k+1)) (le : a≤b) (q : ℝ≥0)
    (large : ∀i : Fin k,a.val≤i.val→i.val<b.val→unit i≤q) :
    (amount t a b:ℝ)/(q:ℝ)≤(W).values.get b-(W).values.get a := by
  by_cases same : a=b
  · subst b;change |t.values.get a-t.values.get a|/(q:ℝ)≤_;simp
  have less := lt_of_le_of_ne le same
  let i : Fin k := ⟨a.val,Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ b.isLt)⟩
  have qp : 0<(q:ℝ) := by exact_mod_cast (pos i).trans_le (large i le_rfl less)
  let f := fun j : Fin (k+1) => (W).values.get j-t.values.get j/(q:ℝ)
  have mono : f a≤f b := by
    apply slopes _ a b le
    intro j left right
    have paid : (fees.get j:ℝ)/(q:ℝ)≤(fees.get j:ℝ)/(unit j:ℝ) :=
      div_le_div_of_nonneg_left (fees.get j).coe_nonneg (by exact_mod_cast pos j) (by exact_mod_cast large j left right)
    change (W).values.get j.castSucc-t.values.get j.castSucc/(q:ℝ)≤(W).values.get j.succ-t.values.get j.succ/(q:ℝ)
    rw [(W).step,t.step,add_div]
    have read : (rates (fees:=fees) unit).get j=fees.get j/unit j := Vector.getElem_ofFn _
    rw [read,NNReal.coe_div]
    linarith
  change |t.values.get a-t.values.get b|/(q:ℝ)≤_
  rw [abs_of_nonpos (sub_nonpos.mpr (increasing t le)),neg_sub,sub_div]
  exact (by dsimp only [f] at mono;linarith)

def bill (xs : List (Fin (k+1))) : ℝ :=
  ((xs.zip xs.tail).map fun pair => (amount t pair.1 pair.2:ℝ)/(ceiling unit pair.1 pair.2:ℝ)).sum

include pos in
theorem bounded (xs : List (Fin (k+1))) (sorted : xs.Pairwise (·≤·)) :
    bill t unit xs≤∑i : Fin k,(fees.get i:ℝ)/(unit i:ℝ) := by
  have tail (a : Fin (k+1)) (ys : List (Fin (k+1))) (ordered : (a::ys).Pairwise (·≤·)) :
      bill t unit (a::ys)≤(W).values.get (Fin.last k)-(W).values.get a := by
    induction ys generalizing a with
    | nil => exact sub_nonneg.mpr (increasing (W) (Fin.le_last _))
    | cons b ys ih =>
      have pay := interval t unit pos a b ((List.pairwise_cons.mp ordered).1 b List.mem_cons_self)
        (ceiling unit a b) (covers unit a b)
      have rest := ih b (List.pairwise_cons.mp ordered).2
      change (amount t a b:ℝ)/_+bill t unit (b::ys)≤_
      linarith
  have addUp : ∑i : Fin k,(fees.get i:ℝ)/(unit i:ℝ)=(W).values.get (Fin.last k)-(W).values.get 0 := by
    have tele := NativeDiscoveryPackets.telescope (fun i => -(W).values.get i)
    calc
      _ = ∑i : Fin k,(-(W).values.get i.castSucc-(-(W).values.get i.succ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(W).step]
        have eq : (rates (fees:=fees) unit).get i=fees.get i/unit i := Vector.getElem_ofFn _
        rw [eq,NNReal.coe_div];ring
      _ = _ := tele.trans (by ring)
  rw [addUp]
  cases xs with
  | nil => exact sub_nonneg.mpr (increasing (W) (Fin.zero_le _))
  | cons a ys =>
    exact (tail a ys sorted).trans (sub_le_sub_left (increasing (W) (Fin.zero_le a)) _)


open NativeCappedForest (ClockTree)
open OrderedCuts (rank)
def widths : ClockTree→List ℝ≥0
  | .vertex _ => []
  | .join l w r => widths l++w.toNNReal::widths r

theorem size (t : ClockTree) : (widths t).length+1=rank.lpack t := by
  induction t with
  | vertex => rfl
  | join l w r il ir => simp only [widths,List.length_append,List.length_cons,rank.lpack];omega

theorem positive (t : ClockTree) (good : CompleteNativeGrid.PositiveWidths t) (u : ℝ≥0) (seen : u∈widths t) : 0<u := by
  induction t with
  | vertex => contradiction
  | join l w r il ir =>
    rcases List.mem_append.mp seen with L|R
    · exact il good.2.1 L
    · rcases List.mem_cons.mp R with rfl|R
      · exact Real.toNNReal_pos.mpr good.1
      · exact ir good.2.2 R

open ExecutableFrontend (InputEdges SourceMask)
open NativeVariableCenters (Prepared)
open NativeShadowSeeds (seed back)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (Vertex)
open NativeGraftedClocks (Zone Root Forest)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field ordinary)
open NativeOrdinaryGraftedMetric (table)
open NativeMountedInteriorRoads (tape handle)
open NativeMountedInteriorSweep (heads)
open MarkTree (Site)
set_option quotPrecheck false
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {source : Fin n} {mask : SourceMask es source} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p idx ε}
variable (r : Root bank) (actual : r.raw∈NativeBufferedForest.run q limit) (z : Site (plain r.shell))
  (e : Entry q limit p idx ε) (hit : (item r.shell z).cell=some e) (cp : 0<e.out.value)
  (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
local notation "patch" => (fun z : Zone bank => (field z).tree)
local notation "lo" => NativeGraftRanks.offset patch r.shell z
local notation "cap" => rank.lpack (patch (item r.shell z))
local notation "xs" => heads (table r).toArray lo cap
local notation "ts" => tape e cp
local notation "read" => (fun a => (ts).pos (handle e a))

theorem length : (widths (ordinary e cp).tree).length=(ts).length := by
  let E := NativeAtomServiceGraph.localGraph e.out.base.cache (ε/65)
  let conn := NativeAtomServiceGraph.connected e.out.base.cache (ε/65)
  let src := NativeAtomServiceGraph.entrance e.out.base.cache e.out.piece.atom.anchor
  let j := (NativeAtomOrdinaryWord.scale q).rank
  let raw := NativeClippedDiscovery.tree E e.out.value conn src j 4 (by decide) cp
  have h := size (ordinary e cp).tree
  change (widths (ordinary e cp).tree).length+1=rank.lpack (raw.erase NativeOrdinaryAddresses.mark) at h
  rw [NativeClockVolume.erase_size] at h
  change (widths (ordinary e cp).tree).length=(NativeOrdinaryAddresses.emit raw []).length-1
  rw [NativeOrdinaryAddresses.emitted,List.append_nil]
  omega

def costs : Vector ℝ≥0 (ts).length :=
  ⟨(widths (ordinary e cp).tree).toArray,by simpa only [List.size_toArray] using length e cp⟩

theorem live (i : Fin (ts).length) : 0<(costs e cp).get i :=
  positive (ordinary e cp).tree (ordinary e cp).widths _ (List.getElem_mem (l:=widths (ordinary e cp).tree) (i.isLt.trans_eq (length e cp).symm))

include actual hit mode in
theorem ordered : ((xs).map read).Pairwise (·≤·) := by
  let first := fun i : Fin cap => (((table r).toArray[lo+i.val]?).bind List.head?)
  have eq : heads (table r).toArray lo cap=(List.finRange cap).filterMap first := by
    have all : (List.finRange cap).map Fin.val=List.range cap := by
      apply List.ext_getElem <;> simp
    simp only [heads,←all,List.filterMap_map,Function.comp_def,first]
  rw [eq]
  apply List.pairwise_map.mpr
  apply List.pairwise_filterMap.mpr
  apply (List.pairwise_lt_finRange cap).imp
  intro i j less a left b right
  have L := (NativeMountedInteriorCoverage.primary r actual z e hit cp mode a i left).2
  have R := (NativeMountedInteriorCoverage.primary r actual z e hit cp mode b j right).2
  exact (show (read a).val≤(read b).val by rw [L,R];exact less.le)

def relative (a b : Vertex q × Fin 4) := ceiling (costs e cp).get (read a) (read b)

variable (f : Forest bank) (eps : 0<ε)
local notation "paid" => NativeOrdinaryGraftedMetric.pick (NativeOrdinaryGraftedMetric.base q)
  (NativeOrdinaryBoundaryMetric.buckets (NativeMountedExteriorInstall.choices f eps))
def outlay : ℝ :=
  (((xs).zip (xs).tail).map (fun w => ((paid w.1.1 w.2.1).amount:ℝ)/(relative e cp w.1 w.2:ℝ))).sum

include actual hit mode in
theorem purchases (issued : r∈f.roots.toList) :
    outlay r z e cp f eps ≤ (455/(ε:ℝ))*(∑i : Fin (ts).length,((ts).fees.get i:ℝ)/((costs e cp).get i:ℝ)) := by
  let pairs := (xs).zip (xs).tail
  let fee := fun w : (Vertex q×Fin 4)×(Vertex q×Fin 4) => (((ts).amount (handle e w.1) (handle e w.2):ℝ)/(relative e cp w.1 w.2:ℝ))
  have original (w) (member : w∈pairs) : ((paid w.1.1 w.2.1).amount:ℝ)/(relative e cp w.1 w.2:ℝ) ≤ (455/(ε:ℝ))*fee w := by
    obtain ⟨o,found,A,B,cost⟩ := NativeMountedInteriorCoverage.gap r actual z e hit cp mode eps w.1 w.2 member
    have cheap := NativeMountedExteriorInstall.purchased_interior f eps r issued o found
    have eq := congrArg₂ (fun x y => (paid x y).amount) A B
    have measured := eq.symm.le.trans (cheap.trans_eq cost)
    have same := div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr measured) (relative e cp w.1 w.2).coe_nonneg
    simpa only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,fee,mul_div_assoc] using same
  have total := List.sum_le_sum original
  change outlay r z e cp f eps≤(pairs.map (fun x => (455/(ε:ℝ))*fee x)).sum at total
  rw [List.sum_map_mul_left] at total
  apply total.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have raw := bounded (ts).sums (costs e cp).get (live e cp) ((xs).map read) (ordered r actual z e hit cp mode)
  apply le_trans _ raw
  exact le_of_eq (by simp only [bill,pairs,fee,relative,←List.map_tail,List.zip_map,List.map_map,Function.comp_def,NativeOrdinaryBoundaryMetric.Tape.amount,Prod.map_fst,Prod.map_snd])

end UndirectedSSSP.NativeMountedInteriorCharges
