import ScaleCover
import ThresholdComponents
import DistanceEstimate

/-! A permanent-band distance estimate constructed from deterministic
partitions of the actual contracted graph. Both the padding and the diameter
premises of the finest-common-level estimate are derived from this construction. -/
namespace UndirectedSSSP.BandOracle
open scoped NNReal
open Finset MetricBalls ScaleCover
open OriginalSSSP (Edges)
variable {n m : Nat}

def base (es : Edges n m) (v : Fin n) := 1+(OriginalSSSP.row es v).length
theorem base_pos (es : Edges n m) (v : Fin n) : 0<base es v := by unfold base;omega

def step (a : ℝ≥0) (j : Nat) := a*2^j
noncomputable def levels (a : ℝ≥0) (top : Nat) := (List.range (top+1)).map (step a)
theorem level_mem (a : ℝ≥0) {j top : Nat} (h : j≤top) : step a j∈levels a top :=
  List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩

def fee (_es : Edges n m) (top : Nat) := 12*(top+1)
def limit (es : Edges n m) (top : Nat) :=
  2*(2*fee es top*((3*mass (base es) univ).log2+1)+1)
def factor (es : Edges n m) (top : Nat) := 2^((limit es top).log2+1)
theorem limit_le (es : Edges n m) (top : Nat) : limit es top≤factor es top := Nat.lt_log2_self.le

noncomputable def active (es : Edges n m) (a : ℝ≥0) (top : Nat) (s : Fin n) : Sites n :=
  assigned es (base es) (base_pos es) (levels a top) (by simp [levels]) s

noncomputable def pieces (es : Edges n m) (a : ℝ≥0) (top : Nat) (s : Fin n) (j : Nat) :=
  partition es (step a j) (importance (base es) (active es a top s)) (fee es top) univ

noncomputable def shared (es : Edges n m) (a : ℝ≥0) (top : Nat) (s v : Fin n) (j : Nat) :=
  (pieces es a top s j).any (fun p => decide (s∈p.middle ∧ v∈p.middle))

theorem shared_iff (es : Edges n m) (a : ℝ≥0) (top : Nat) (s v : Fin n) (j : Nat) :
    shared es a top s v j = true ↔ ∃ p∈pieces es a top s j, s∈p.middle ∧ v∈p.middle := by simp [shared]

theorem padding (es : Edges n m) (a : ℝ≥0) (top : Nat) (s v : Fin n) {c : ℝ≥0}
    (dist : OriginalSSSP.labels es s v=some c) {j : Nat} (within : j≤top) (near : c≤step a j) :
    shared es a top s v j=true := by
  apply (shared_iff ..).mpr
  simpa [pieces,active,fee,levels] using simultaneous es (base es) (base_pos es)
    (levels a top) (by simp [levels]) s v (level_mem a within) dist near

theorem mass_bound (es : Edges n m) (a : ℝ≥0) (top : Nat) (s : Fin n) :
    mass (importance (base es) (active es a top s)) univ ≤ 3*mass (base es) univ := by
  let u := active es a top s
  let b := mass (base es) univ
  let c := boost b u.card
  have inU : s∈u := (assigned_spec es (base es) (base_pos es) (levels a top) (by simp [levels]) s).1
  have positive : 0<u.card := card_pos.mpr ⟨_,inU⟩
  have cardinal : u.card≤b := by
    calc
      _ = u.sum (fun _ => 1) := by simp
      _ ≤ mass (base es) u := Finset.sum_le_sum (fun x _ => base_pos es x)
      _ ≤ b := mass_mono _ (subset_univ _)
  have fee : c*u.card≤2*b := boost_small positive cardinal
  change mass (weight (base es) u c) univ ≤ 3*b
  rw [weight_sum,univ_inter]
  change b+c*u.card≤3*b
  omega

theorem cell (es : Edges n m) (a : ℝ≥0) (top : Nat) (s v : Fin n) {c : ℝ≥0}
    (dist : OriginalSSSP.labels es s v=some c) {j : Nat} (same : shared es a top s v j=true) :
    c ≤ (factor es top:ℝ≥0)*step a j := by
  obtain ⟨p,carved,l,r⟩ := (shared_iff _ _ _ _ _ _).mp same
  let w := importance (base es) (active es a top s)
  have wp (v) : 0<w v := (base_pos es v).trans_le (Nat.le_add_right _ _)
  have qp : 0<fee es top := by simp [fee]
  obtain ⟨z,path,cost⟩ := MetricPadding.cells_short es w wp _ qp _ _ carved l r
  have log : (mass w univ).log2≤(3*mass (base es) univ).log2 :=
    Nat.le_of_succ_le_succ (LocalCosts.bits_mono (mass_bound es a top s))
  have bound : 2*(2*fee es top*((mass w univ).log2+1)+1) ≤ factor es top :=
    (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.mul_le_mul_left (2*fee es top)
      (Nat.succ_le_succ log)))).trans (limit_le _ _)
  exact ((OriginalSSSP.exact_label dist).2 _ path).trans (cost.trans (scale_mono (step a j) bound))

noncomputable def estimate (es : Edges n m) (a : ℝ≥0) (top : Nat) (s v : Fin n) : ℝ≥0 :=
  2*(factor es top:ℝ≥0)*step a (DistanceEstimate.common (shared es a top s v) (top+1))

theorem estimate_spec (es : Edges n m) (a : ℝ≥0) (top : Nat) (s v : Fin n) {c physical : ℝ≥0}
    (positive : 0<a) (dist : OriginalSSSP.labels es s v=some c) (bottom : a≤c)
    (contract : c≤physical) (lift : physical≤c+a) (cover : c≤step a top) :
    physical≤estimate es a top s v ∧ estimate es a top s v≤4*(factor es top:ℝ≥0)*physical := by
  have factorpos : 1≤factor es top := Nat.one_le_pow _ _ (by decide)
  have one : (1:ℝ) ≤ (factor es top:ℝ) := by exact_mod_cast factorpos
  have coerce (j : Nat) : (step a j:ℝ)=DyadicTable.grid a j := by simp [step,DyadicTable.grid]
  have small : (c:ℝ)≤DyadicTable.grid a top := by rw [←coerce];exact_mod_cast cover
  have padded (j : Nat) (hj : j≤top) (near : (c:ℝ)≤DyadicTable.grid a j) :
      shared es a top s v j=true := padding es a top _ _ dist hj (by rw [←coerce] at near;exact_mod_cast near)
  have size (j : Nat) (_ : j≤top) (same : shared es a top s v j=true) :
      (c:ℝ) ≤ factor es top * DyadicTable.grid a j := by
    rw [←coerce]
    exact_mod_cast cell es a top s v dist same
  have both := DistanceEstimate.estimate (a := (a:ℝ)) (contracted := (c:ℝ)) (physical := (physical:ℝ))
    (diameter := (factor es top:ℝ)) (top := top) (by exact_mod_cast positive) one
    (by exact_mod_cast bottom) (by exact_mod_cast contract) (by exact_mod_cast lift) small
    (shared es a top s v) padded size
  change _≤2*_*(step _ _) ∧ 2*_*(step _ _)≤_
  obtain ⟨lo,hi⟩ := both
  rw [←coerce] at lo hi
  exact_mod_cast And.intro lo hi


theorem cheap_path (es : Edges n m) (upper : ℝ≥0) {s v : Fin n}
    (p : Bottleneck.Path (ThresholdComponents.strictEdge (OriginalSSSP.Graph es) upper) s v) :
    ∃ d, OriginalOutput.OriginalWalk (OriginalSSSP.Graph es) s v d ∧ d≤n*upper := by
  let one : Fin n → Unit := fun _ => ()
  have wrap (x y : Fin n) (old : ThresholdComponents.strictEdge (OriginalSSSP.Graph es) upper x y) :
      BandContraction.small (OriginalSSSP.Graph es) one upper x y := by
    obtain ⟨i,w,e,small⟩ := old
    exact ⟨rfl,i,w,e,small.le⟩
  obtain ⟨d,walk,price⟩ := BandContraction.fiber_price (p.mono (fun {x y} h => wrap x y h))
  exact ⟨d,walk,by simpa [BandContraction.fiber,one] using price⟩

noncomputable def bandValue (es : Edges n m) (tau a : ℝ≥0) (top : Nat) (s v : Fin n) :=
  let q := ThresholdComponents.label es tau
  estimate (ThresholdComponents.quotient es q) a top (q s) (q v)

/-- The query, contraction, partitions, padding rounds, and common level all
use the actual input. The two path conditions specify membership in the
selected bottleneck band. -/
theorem original_band (es : Edges n m) (tau a upper : ℝ≥0) (top : Nat) (s v : Fin n)
    (positive : 0<a) (scale : tau<a) (mass : n*tau≤a) (covered : n*upper≤step a top)
    (lower : ¬Bottleneck.Path (ThresholdComponents.strictEdge (OriginalSSSP.Graph es) a) s v)
    (upperPath : Bottleneck.Path (ThresholdComponents.strictEdge (OriginalSSSP.Graph es) upper) s v) :
    let q := ThresholdComponents.label es tau
    let z := bandValue es tau a top s v
    ∃ d, OriginalSSSP.labels es s v=some d ∧ d≤z ∧
      z≤4*(factor (ThresholdComponents.quotient es q) top:ℝ≥0)*d := by
  let q := ThresholdComponents.label es tau
  let gs := ThresholdComponents.quotient es q
  obtain ⟨u,path,bound⟩ := cheap_path es upper upperPath
  have projected := ZeroContraction.project_walk q path
  rw [←ThresholdComponents.project_eq] at projected
  obtain ⟨c,hc,cheap⟩ := OriginalSSSP.reachable_label projected
  obtain ⟨d,hd,lo,contract,lift⟩ := ThresholdComponents.band_bounds es tau a s v scale mass lower hc
  exact ⟨d,hd,estimate_spec gs a top (q s) (q v) positive hc lo contract lift
    (cheap.trans (bound.trans covered))⟩

end UndirectedSSSP.BandOracle
