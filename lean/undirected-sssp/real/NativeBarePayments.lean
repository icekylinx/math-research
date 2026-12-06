import NativeBareAncestry
import NativeBareWindows
import BoxVolume

/-! Pay each occupied width calendar by the genuine DFS ancestors of its
maximum-horizon witness in the same comparison component. The fixed
tail charge sums geometrically over its distinct doubling widths. -/
noncomputable section
namespace UndirectedSSSP.NativeBarePayments

open scoped NNReal BigOperators
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "bare" => (F).bare
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "len" => NativeBarePriceEdges.length out eta positive limit nonzero
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero
local notation "Block" => NativeBareTables.Block out eta positive limit nonzero
local notation "base" => NativeBareTables.base out eta positive limit nonzero
local notation "win" => (NativeBareWindows.windows out eta positive limit nonzero).get
local notation "ri" => NativeBareRanks.rIndex out eta positive limit nonzero
local notation "li" => NativeBareRanks.lIndex out eta positive limit nonzero
local notation "data" => NativeBarePriceEdges.data out eta positive limit nonzero
private abbrev depth (x : Fin Q) := ((data).get x).item.record.depth
local notation "dep" => depth out eta positive limit nonzero

theorem certificate (x : Fin Q) (l : ℝ≥0) (covers : rad x≤2*l) :
    ∃ys : Finset (Fin Q), len x≤l+∑y∈ys,rad y ∧
      ∀y∈ys,comp y=comp x ∧ rad y≤2*l ∧ dep y≤dep x := by
  generalize depthEq : dep x=fuel
  induction fuel using Nat.strong_induction_on generalizing x with
  | ind fuel ih =>
    by_cases z : len x=0
    · exact ⟨∅,z ▸ zero_le,by simp⟩
    · obtain ⟨u,i,_,edge,count,total,scale⟩ := NativeBareAncestry.parent out eta positive limit nonzero x z
      have parentDepth : dep u+1=dep x := count
      have weight : ((bare).get i).weight≤rad x := by rw [scale]; exact le_max_right _ _
      by_cases same : comp u=comp x
      · have low : rad u≤2*l := (le_max_left _ _).trans (scale ▸ covers)
        obtain ⟨ys,price,location⟩ := ih (dep u) (by omega) u low rfl
        have fresh : x∉ys := fun h => by have d := (location x h).2.2; omega
        refine ⟨insert x ys,?_,?_⟩
        · rw [Finset.sum_insert fresh,total]
          exact (add_le_add price weight).trans_eq (by ac_rfl)
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl|old
          · exact ⟨rfl,covers,depthEq.le⟩
          · have loc := location y old
            exact ⟨loc.1.trans same,loc.2.1,loc.2.2.trans (by omega)⟩
      · have left : len u≤len x := total ▸ le_add_of_nonneg_right zero_le
        have gap := NativeBareComponents.disjoint out eta positive limit nonzero edge same
        have drops : 16*len u<rad x := by
          rcases gap with g|g
          · exact g.1
          · have le : rad u≤16*len x := ((NativeBarePriceEdges.span out eta positive limit nonzero u).1.trans left).trans
              (le_mul_of_one_le_left' (by norm_num))
            exact False.elim (g.1.not_ge le)
        have small : len u≤l := by
          have two : 2*len u≤16*len u := mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ≥0)≤16) zero_le
          exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ≥0)<2)).mp ((two.trans drops.le).trans covers)
        refine ⟨{x},?_,?_⟩
        · rw [Finset.sum_singleton,total]
          exact add_le_add small weight
        · intro y mem
          obtain rfl := Finset.mem_singleton.mp mem
          exact ⟨rfl,covers,depthEq.le⟩

/-- The physical count when the clock runs from zero to its dyadic upper
endpoint, including both boundaries. Time is stored in units of 1/32. -/
def count (x : Fin Q) : Nat := 32*2^((win x).endRank-(win x).lowRank)+1

theorem count_price (x : Fin Q) (pos : 0<rad x) :
    ((count out eta positive limit nonzero x:Nat):ℝ≥0)≤1+64*(len x/(win x).low) := by
  let a := base (comp x)
  have positiveA : 0<a := NativeBareTables.positive_base out eta positive limit nonzero x pos
  have bounds := NativeBareRanks.length_places out eta positive limit nonzero x pos
  have start : ri x≤li x+1 := bounds.1.trans (Nat.le_succ _)
  have add : ri x+(li x+1-ri x)=li x+1 := by omega
  have divide : (2:ℝ≥0)^(li x+1-ri x)=(win x).stop/(win x).low := by
    rw [NativeBareWindows.numbered out eta positive limit nonzero pos]
    apply (eq_div_iff (by exact ne_of_gt (mul_pos positiveA (pow_pos (by norm_num) _)))).mpr
    change (2:ℝ≥0)^(li x+1-ri x)*(a*2^(ri x))=a*2^(li x+1)
    conv_rhs => rw [←add,pow_add]
    ac_rfl
  have last := (NativeBareWindows.brackets out eta positive limit nonzero pos).2.2.2
  have ratio := div_le_div_of_nonneg_right last (zero_le : (0:ℝ≥0)≤(win x).low)
  have ord (x : Fin Q) (pos : 0<rad x) : (win x).endRank=li x+1 ∧ (win x).lowRank=ri x := by
    rw [NativeBareWindows.numbered out eta positive limit nonzero pos]; exact ⟨rfl,rfl⟩
  rw [count,(ord x pos).1,(ord x pos).2]
  push_cast
  rw [divide]
  calc 32*((win x).stop/(win x).low)+1 ≤ 32*(2*len x/(win x).low)+1 := add_le_add_left (mul_le_mul_of_nonneg_left ratio (by norm_num)) _
       _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- Distinct occupied component/rank pairs each choose one real horizon
witness. The result counts every cell in their padded numeric calendars. -/
theorem calendar_slots (bs : Finset (Block × Nat)) (pick : Block × Nat → Fin Q)
    (real : ∀b∈bs,comp (pick b)=b.1 ∧ ri (pick b)=b.2 ∧ 0<rad (pick b)) :
    (∑b∈bs,count out eta positive limit nonzero (pick b))≤65*bs.card+256*Q := by
  classical
  let width (b : Block × Nat) := base b.1*2^b.2
  have prop (b) (h : b∈bs) :
      (win (pick b)).low=width b ∧ 0<base b.1 ∧ rad (pick b)≤2*width b := by
    obtain ⟨cc,rr,pp⟩ := real b h
    have named := NativeBareWindows.numbered out eta positive limit nonzero pp
    have right := (NativeBareWindows.brackets out eta positive limit nonzero pp).2.1.le
    have low : (win (pick b)).low=width b := by rw [named]; change base (comp (pick b))*2^(ri (pick b))=_; rw [cc,rr]
    exact ⟨low,cc ▸ NativeBareTables.positive_base out eta positive limit nonzero _ pp,low ▸ right⟩
  let paid (b : Block × Nat) := if h : b∈bs then (certificate out eta positive limit nonzero (pick b) (width b) (prop b h).2.2).choose else ∅
  have witness (b) (h : b∈bs) : len (pick b)≤width b+∑ y∈paid b,rad y ∧
      ∀y∈paid b,comp y=b.1 ∧ rad y≤2*width b := by
    simp only [paid,dite_eq_left h]
    have collect := (certificate out eta positive limit nonzero (pick b) (width b) (prop b h).2.2).choose_spec
    exact ⟨collect.1,fun y hy => ⟨(collect.2 y hy).1.trans (real b h).1,(collect.2 y hy).2.1⟩⟩
  let charge (b : Block × Nat) (y : Fin Q) : ℝ≥0 := if y∈paid b then rad y/width b else 0
  have local_sum (b) : (∑y,charge b y)=∑y∈paid b,rad y/width b := by simp [charge]
  have each (b) (h : b∈bs) : (count out eta positive limit nonzero (pick b):ℝ≥0)≤65+64*(∑y,charge b y) := by
    have posBase := (prop b h).2.1
    have wp : 0<width b := mul_pos posBase (pow_pos (by norm_num) _)
    have cost := count_price out eta positive limit nonzero (pick b) (real b h).2.2
    rw [(prop b h).1] at cost
    have q := div_le_div_of_nonneg_right (witness b h).1 wp.le
    rw [add_div,div_self wp.ne'] at q
    calc _ ≤ 1+64*(len (pick b)/width b) := cost
         _ ≤ 1+64*(1+(∑y∈paid b,rad y)/width b) := add_le_add le_rfl (mul_le_mul_of_nonneg_left q (by norm_num))
         _ = 65+64*(∑ y,charge b y) := by rw [local_sum]; simp only [div_eq_mul_inv,←Finset.sum_mul]; ring
  have tail (y : Fin Q) : (∑b∈bs,charge b y)≤4 := by
    apply BoxVolume.tail_budget bs paid comp base rad _ y
    intro b h v inBox
    have loc := (witness b h).2 v inBox
    exact ⟨loc.1.symm,(prop b h).2.1,loc.2⟩
  have cap : (∑b∈bs, ∑ y,charge b y)≤4*(Q:ℝ≥0) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑_y : Fin Q,(4:ℝ≥0) := Finset.sum_le_sum (fun y _ => tail y)
         _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have total := Finset.sum_le_sum (s:=bs) (fun b h => each b h)
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum] at total
  have bound : (∑b∈bs,(count out eta positive limit nonzero (pick b):ℝ≥0))≤65*bs.card+256*Q := by
    calc _ ≤ (bs.card:ℝ≥0)*65+64*(∑b∈bs,∑y,charge b y) := by simpa only [nsmul_eq_mul] using total
         _ ≤ (bs.card:ℝ≥0)*65+64*(4*(Q:ℝ≥0)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (by norm_num))
         _ = _ := by ring
  exact_mod_cast bound

end UndirectedSSSP.NativeBarePayments
