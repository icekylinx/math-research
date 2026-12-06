import SupportVolume
import SSSP.ScaleAccounting

/-! Uniform numerical stretch for the final, attained names of the actual
dictionary. The estimates may choose different partition factors in each
band and each support snapshot. -/
namespace UndirectedSSSP.DictionaryStretch
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open DictionaryRun (Input)
open CoarseDictionary (width degree cutoffExponent)
variable {n m : Nat}

def batchFee (G : Input n m) := 16*n*(DictionaryRun.top G+1)
def capacity (G : Input n m) := n+batchFee G*(degree n m*degree n m)

theorem width_pos (n m : Nat) : 0<width n m := Nat.zero_lt_succ _
theorem n_lt_power (n m : Nat) : n<2^(width n m) := by
  have := Nat.lt_log2_self (n := n+m+2)
  unfold width
  omega

theorem rounded (u : Nat) (pos : 0<u) : 2^(u.log2+1)≤2*u := by
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le pos.ne')

theorem degree_le (n m : Nat) : degree n m≤2*width n m^4 :=
  rounded _ (Nat.pow_pos (width_pos ..))

theorem cutoff_le (n m : Nat) : 2^(cutoffExponent n m)≤4096*(width n m)^6 := by
  let d := degree n m
  let x := width n m
  have round := rounded (1024*d*x^2) (Nat.mul_pos (Nat.mul_pos (by decide) (CoarseDictionary.degree_positive ..))
    (Nat.pow_pos (width_pos ..)))
  have grow := Nat.mul_le_mul_right (x^2) (Nat.mul_le_mul_left 1024 (degree_le n m))
  exact round.trans ((Nat.mul_le_mul_left 2 grow).trans_eq (by dsimp only [x];ring))

theorem top_le (G : Input n m) : DictionaryRun.top G+1≤7*width n m := by
  have w := width_pos n m
  have earlier := Nat.mul_lt_mul_of_pos_left (n_lt_power n m) (by decide : 0<4)
  have limit : 4*n<2^(width n m+2) := by rw [Nat.pow_add];nlinarith
  have small : (4*n).log2<width n m+2 := by
    by_cases zero : 4*n=0
    · simp [zero]
    · exact (Nat.log2_lt zero).mpr limit
  dsimp [DictionaryRun.top,PermanentBands.exponent]
  omega

theorem capacity_le (G : Input n m) : capacity G≤449*n*(width n m)^9 := by
  let x := width n m
  have wp : 1≤x^9 := Nat.one_le_pow _ _ (width_pos n m)
  have add := Nat.mul_le_mul_left n wp
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul_left (16*n) (top_le G))
    (Nat.mul_le_mul (degree_le n m) (degree_le n m))
  calc
    _ ≤ n*x^9+((16*n)*(7*x))*((2*x^4)*(2*x^4)) := Nat.add_le_add (by simpa using add) bound
    _ = _ := by dsimp [x];ring

theorem capacity_pow (G : Input n m) : capacity G≤2^(19*width n m) := by
  let w := width n m
  have positive := width_pos n m
  have co : 449≤2^(9*w) := (by decide : 449≤2^9).trans (Nat.pow_le_pow_right (by decide) (by dsimp only [w];omega))
  have nn : n≤2^w := (n_lt_power n m).le
  have ww : w≤2^w := Nat.le_trans (Nat.le_succ _) (ScaleAccounting.linear_le_pow _)
  have high := Nat.mul_le_mul (Nat.mul_le_mul co nn) (Nat.pow_le_pow_left ww 9)
  calc
    _ ≤ 449*n*w^9 := capacity_le G
    _ ≤ 2^(9*w)*2^w*(2^w)^9 := high
    _ = _ := by rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add];congr 1;dsimp [w];omega

theorem row_size (es : Edges n m) (v : Fin n) : (OriginalSSSP.row es v).length≤2*m := by
  have add (e : OriginalOutput.Edge (Fin n) ℝ≥0) : (OriginalSSSP.endings e v).length≤2 := by
    unfold OriginalSSSP.endings;split <;> split <;> simp
  have bound (xs : List (Fin m)) :
      (xs.flatMap (fun i => (OriginalSSSP.endings (es.get i) v).map (fun y => (y,i)))).length≤2*xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
      have short := add (es.get i)
      omega
  simpa [OriginalSSSP.row] using bound (List.finRange m)

theorem total_mass (es : Edges n m) :
    MetricBalls.mass (BandOracle.base es) univ≤n*(1+2*m) := by
  unfold MetricBalls.mass
  calc
    _ ≤ ∑ _v : Fin n, (1+2*m) := sum_le_sum (fun v _ => Nat.add_le_add_left (row_size es v) 1)
    _ = _ := by simp [Nat.mul_comm]

theorem mass_power (G : Input n m) {k r : Nat} (es : Edges k r) (size : k≤2*capacity G) (small : r≤capacity G) :
    3*MetricBalls.mass (BandOracle.base es) univ ≤ 2^(43*width n m) := by
  let w := width n m
  let H := 2^(19*w)
  have pos : 1≤H := Nat.one_le_pow _ _ (by decide)
  have a := size.trans (Nat.mul_le_mul_left _ (capacity_pow G))
  have b := Nat.mul_le_mul_left 2 (small.trans (capacity_pow G))
  have bound : 1+2*r≤3*H := by change 2*r≤2*H at b;omega
  have range := Nat.mul_le_mul_left 3 ((total_mass es).trans (Nat.mul_le_mul a bound))
  have extra : 18≤2^(5*w) := (by decide : 18≤2^5).trans (Nat.pow_le_pow_right (by decide) (by have := width_pos n m;dsimp only [w];omega))
  calc
    _ ≤ 3*(2*H*(3*H)) := range
    _ = 18*(H*H) := by ring
    _ ≤ 2^(5*w)*(H*H) := Nat.mul_le_mul_right _ extra
    _ = _ := by dsimp only [H];rw [←Nat.pow_add,←Nat.pow_add];congr 1;dsimp [w];omega

theorem factor_le (G : Input n m) (ids : List (Fin m)) (size : ids.length≤capacity G) (b : SupportNames.Band) :
    DictionaryProbe.factor G.edges ids b (DictionaryRun.top G)≤(31000*(width n m)^2:Nat) := by
  let z := DictionaryRun.top G
  let raw := DictionaryProbe.rows G.edges ids b z
  let es := TrimmedMetric.compress raw
  let r := (TrimmedMetric.ids (SparseBands.quotient G.edges ids b.threshold) (BandOracle.step b.bottom z)).length
  have rBound : r≤ids.length := by
    have h := List.length_filter_le (l := List.finRange ids.length)
      (p := fun i => decide (((SparseBands.quotient G.edges ids b.threshold).get i).left≠
      ((SparseBands.quotient G.edges ids b.threshold).get i).right ∧
      ((SparseBands.quotient G.edges ids b.threshold).get i).weight≤BandOracle.step b.bottom z))
    simpa [r,TrimmedMetric.ids] using h
  have small : r≤capacity G := rBound.trans size
  have site : (TrimmedMetric.sites raw).length≤2*capacity G :=
    (TrimmedMetric.site_count raw).trans (Nat.mul_le_mul_left _ small)
  have mass := mass_power G es site small
  have fee := LocalCosts.bits_mono mass
  rw [Accounting.bits,Accounting.bits,Nat.log2_two_pow] at fee
  have wp := width_pos n m
  have logcap : (3*MetricBalls.mass (BandOracle.base es) univ).log2+1≤44*width n m := by omega
  have cap := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 12 (top_le G))) logcap
  have roundedB := rounded (BandOracle.limit es z) (by simp [BandOracle.limit])
  change (BandOracle.factor es z:ℝ≥0)≤_
  exact_mod_cast (show BandOracle.factor es z≤31000*(width n m)^2 by
    change 2^((BandOracle.limit es z).log2+1)≤_
    have normalize : (2*(12*(7*width n m)))*(44*width n m)=7392*(width n m)^2 := by ring
    rw [normalize] at cap
    change 2*(12*(z+1))*((3*MetricBalls.mass (BandOracle.base es) univ).log2+1)≤7392*width n m^2 at cap
    change 2^((BandOracle.limit es z).log2+1)≤2*(2*(2*(12*(z+1))*((3*MetricBalls.mass (BandOracle.base es) univ).log2+1)+1)) at roundedB
    have pos : 0<(width n m)^2 := Nat.pow_pos wp
    omega)

noncomputable section

def rate (n m : Nat) : ℝ≥0 := (254000000*(width n m)^8:Nat)

theorem allowance_le (G : Input n m) (ids : List (Fin m)) (size : ids.length≤capacity G) (batch : List (Fin m)) :
    DictionaryRun.allowance G ids (cutoffExponent n m) batch≤rate n m := by
  let h := cutoffExponent n m
  let w := width n m
  have wp : 0<w := width_pos n m
  have lg := LocalCosts.bits_mono (show n≤n+m+2 by omega)
  change n.log2+1≤w at lg
  have wp8 : w≤w^8 := Nat.le_self_pow (by decide) w
  have overhead : DictionaryRun.detour G≤rate n m := by
    unfold DictionaryRun.detour rate
    exact_mod_cast (show 6*(n.log2+1)+1≤254000000*w^8 by omega)
  have each (i : Fin m) : (2*DictionaryProbe.factor G.edges ids (DictionaryRun.classBand G i) (DictionaryRun.top G)*(2:ℝ≥0)^h)≤rate n m := by
    have a := factor_le G ids size (DictionaryRun.classBand G i)
    have b : (2:ℝ≥0)^h≤(4096*w^6:Nat) := by exact_mod_cast cutoff_le n m
    have high := mul_le_mul' (mul_le_mul_of_nonneg_left a (show 0 ≤ (2 : ℝ≥0) from zero_le)) b
    apply high.trans
    have coeff : 2*(31000*w^2)*(4096*w^6) ≤ 254000000*w^8 := by
      calc
        _ = 253952000*w^8 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    unfold rate
    exact_mod_cast coeff
  have saved (xs : List (Fin m)) : FiniteMetric.maxOf 0 (xs.map (fun i =>
        2*DictionaryProbe.factor G.edges ids (DictionaryRun.classBand G i) (DictionaryRun.top G)*(2:ℝ≥0)^h))≤rate n m := by
    induction xs with
    | nil => exact zero_le
    | cons i xs ih => exact max_le (each i) ih
  exact max_le overhead (saved batch)

theorem accumulate (G : Input n m) (s : DictionaryRun.Stage m) (jobs : List (List (Fin m)))
    (distinct : ∀ b∈jobs, b.Nodup) (room : s.ids.length+batchFee G*jobs.length≤capacity G)
    (rate0 : s.bound≤rate n m) :
    let result := DictionaryRun.execute G (cutoffExponent n m) s jobs
    result.ids.length≤capacity G ∧ result.bound≤rate n m := by
  induction jobs generalizing s with
  | nil => exact ⟨by simpa [DictionaryRun.execute] using room,rate0⟩
  | cons b bs ih =>
    have fee := SupportVolume.next_length G s.ids (cutoffExponent n m) (distinct _ (List.mem_cons_self ..))
    have newSize : (DictionaryRun.step G (cutoffExponent n m) s b).ids.length≤s.ids.length+batchFee G := fee
    have inside : s.ids.length≤capacity G := (Nat.le_add_right _ _).trans room
    apply ih (s := DictionaryRun.step G (cutoffExponent n m) s b) (fun t ht => distinct t (List.mem_cons_of_mem _ ht))
    · rw [List.length_cons,Nat.mul_succ] at room
      omega
    · exact max_le rate0 (allowance_le G s.ids inside b)

theorem final_bounds (G : Input n m) :
    (CoarseDictionary.final G).ids.length≤capacity G ∧ (CoarseDictionary.final G).bound≤rate n m := by
  let s : DictionaryRun.Stage m := ⟨PermanentBands.handles G.edges,0⟩
  have jobs : (CoarseDictionary.batches G).length=degree n m*degree n m := by
    simp [CoarseDictionary.batches,MatchingProgram.jobs]
  unfold CoarseDictionary.final
  apply accumulate G s _ (SupportVolume.unique_jobs G)
  · rw [jobs]
    exact Nat.add_le_add_right (BandSites.tree_size G.edges) _
  · exact zero_le

theorem named_detour (G : Input n m) (i : Fin m) :
    let j := CoarseDictionary.representative G i
    (CoarseDictionary.table G).get (CoarseDictionary.address G i)=some j ∧
    CoarseDictionary.name G i=(G.edges.get j).weight ∧ CoarseDictionary.name G i≤(G.edges.get i).weight ∧
    ∃ d, OriginalOutput.OriginalWalk (PhysicalSpanner.mask G.edges (CoarseDictionary.final G).ids.toFinset)
      (G.edges.get i).left (G.edges.get i).right d ∧ d≤(31496000000000*(width n m)^10:Nat)*CoarseDictionary.name G i := by
  obtain ⟨found,attains,cheaper,d,path,short⟩ := CoarseDictionary.dictionary G i
  obtain ⟨size,safe⟩ := final_bounds G
  have B := factor_le G _ size (DictionaryRun.classBand G (CoarseDictionary.representative G i))
  have bound := mul_le_mul' (mul_le_mul_of_nonneg_left B (show 0 ≤ (4 : ℝ≥0) from zero_le)) (mul_le_mul_of_nonneg_right safe (show 0 ≤ (CoarseDictionary.name G i) from zero_le))
  refine ⟨found,attains,cheaper,d,path,short.trans (bound.trans_eq ?_)⟩
  unfold rate
  push_cast
  ring

end
end UndirectedSSSP.DictionaryStretch
