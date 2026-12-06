import NativeClassSpans

/-! A crossing between two positive short grids identifies the child
origin in the common grid. Its physical endpoints are exact local table
entries. Only the interval within the wide near-test allowance around
the parent's known physical rank is searched. -/
noncomputable section
namespace UndirectedSSSP.NativeOctaveOffsets
open scoped NNReal

def Fits (g x : ℝ≥0) (j : Nat) := g*2^j≤x ∧ x<g*2^(j+1)

private theorem exists_rank {g x : ℝ≥0} (positive : 0<g) (lower : g≤x) : ∃j,Fits g x j := by
  have one : 1≤x/g := (le_div_iff₀ positive).mpr (by simpa using lower)
  obtain ⟨j,lo,hi⟩ := exists_nat_pow_near one (by norm_num : (1:ℝ≥0)<2)
  exact ⟨j,by simpa only [mul_comm ((2:ℝ≥0)^j)] using (le_div_iff₀ positive).mp lo,
    by simpa only [mul_comm ((2:ℝ≥0)^(j+1))] using (div_lt_iff₀ positive).mp hi⟩

def ideal (g x : ℝ≥0) := if h : 0<g ∧ g≤x then (exists_rank h.1 h.2).choose else 0

theorem ideal_spec {g x : ℝ≥0} (positive : 0<g) (lower : g≤x) : Fits g x (ideal g x) := by
  rw [ideal,dite_eq_left ⟨positive,lower⟩]; exact (exists_rank positive lower).choose_spec

theorem unique {g x : ℝ≥0} {a b : Nat} (left : Fits g x a) (right : Fits g x b) : a=b := by
  have ordered {i j : Nat} (f : Fits g x i) (h : Fits g x j) : i≤j := by
    by_contra! rev
    exact h.2.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) rev) zero_le).trans f.1)
  exact (ordered left right).antisymm (ordered right left)

theorem origin {g : ℝ≥0} (positive : 0<g) : ideal g g=0 := by
  apply unique (ideal_spec positive le_rfl)
  constructor
  · simp
  · simpa using (lt_mul_of_one_lt_right positive (by norm_num : (1:ℝ≥0)<2))

theorem translate {g x : ℝ≥0} {i : Nat} (fit : Fits g x i) (j : Nat) : Fits g (x*2^j) (i+j) := by
  constructor
  · simpa only [pow_add,mul_assoc] using mul_le_mul_of_nonneg_right fit.1 (show 0≤(2:ℝ≥0)^j from zero_le)
  · have high := mul_lt_mul_of_pos_right fit.2 (by positivity : 0<(2:ℝ≥0)^j)
    rwa [show i+j+1=i+1+j by omega,pow_add (2:ℝ≥0) (i+1) j,←mul_assoc]

theorem near {g x y : ℝ≥0} {i j p : Nat} (a : Fits g x i) (b : Fits g y j) (price : y≤2^p*x) : j≤i+p := by
  by_contra! order
  have strict : y<g*2^(i+p+1) := price.trans_lt ((mul_lt_mul_of_pos_left a.2 (by positivity)).trans_eq (by
    rw [show i+p+1=(i+1)+p by omega,pow_add]; ring))
  exact strict.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) order) zero_le).trans b.1)

def transfer (xs : Array ℝ≥0) (limit jump parent srcRank dstRank : Nat) (cost : ℝ≥0) : Nat × Nat :=
  let center := parent+srcRank
  let lo := center-jump
  let hi := min limit (center+jump)
  let r := DyadicTable.locate xs 0 cost lo (hi-lo)
  (r.1-dstRank,r.2)

theorem work (xs : Array ℝ≥0) (limit jump parent srcRank dstRank : Nat) (cost : ℝ≥0) :
    (transfer xs limit jump parent srcRank dstRank cost).2≤2*jump := by
  have ub := DyadicTable.comparisons (fun i => xs[i]?.getD 0) cost (parent+srcRank-jump) (min limit (parent+srcRank+jump)-(parent+srcRank-jump))
  have bits_le (n : Nat) : DyadicTable.bits n≤n := by
    by_cases zero : n=0
    · simp [DyadicTable.bits,zero]
    · have lt := (Nat.log2_lt zero).mpr (Nat.lt_two_pow_self (n:=n))
      simp [DyadicTable.bits,zero]; omega
  exact ub.trans ((bits_le _).trans (by omega))

private theorem located (xs : Array ℝ≥0) (g x : ℝ≥0) {lo hi i : Nat} (l : lo≤i) (h : i≤hi)
    (actual : Fits g x i) (read : ∀j,j≤hi+1 → (xs[j]?).getD 0=g*2^j) :
    (DyadicTable.locate xs 0 x lo (hi-lo)).1=i := by
  let val (j : Nat) := (xs[j]?).getD 0
  have bottom : val lo≤x := (read lo (by omega)).le.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) l) zero_le).trans actual.1)
  let r := DyadicTable.predecessor val x lo (hi-lo)
  obtain ⟨_,last,small,atEnd|above⟩ := DyadicTable.predecessor_spec val x lo (hi-lo) bottom
  all_goals
    change r.1≤lo+(hi-lo) at last
    change val r.1≤x at small
    have lower : r.1≤i := by
      by_contra! bad
      exact actual.2.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) bad) zero_le).trans ((read r.1 (by omega)).symm.le.trans small))
    change r.1=i
  · change r.1=lo+(hi-lo) at atEnd; omega
  · change x<val (r.1+1) at above
    apply lower.antisymm
    by_contra! bad
    have miss := (read (r.1+1) (by omega)).le.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) bad) zero_le).trans actual.1)
    exact above.not_ge miss

theorem correct (xs : Array ℝ≥0) {limit jump parent child srcRank dstRank : Nat} {g a b : ℝ≥0}
    (src : Fits g a parent) (dst : Fits g b child)
    (left : a*2^srcRank≤2^jump*(b*2^dstRank)) (right : b*2^dstRank≤2^jump*(a*2^srcRank))
    (fits : child+dstRank≤limit) (read : ∀j,j≤limit+1 → (xs[j]?).getD 0=g*2^j) :
    (transfer xs limit jump parent srcRank dstRank (b*2^dstRank)).1=child := by
  have a' := translate src srcRank
  have b' := translate dst dstRank
  have first := near b' a' left
  have last := near a' b' right
  let lo := parent+srcRank-jump
  let hi := min limit (parent+srcRank+jump)
  have idx := located xs g (b*2^dstRank) (lo:=lo) (hi:=hi) (i:=child+dstRank)
    (by dsimp [lo]; omega) (le_min fits last) b' (fun j hj => read j (hj.trans (Nat.add_le_add_right (min_le_left ..) 1)))
  change (DyadicTable.locate xs 0 _ lo (hi-lo)).1-dstRank=child
  rw [idx,Nat.add_sub_cancel]

end UndirectedSSSP.NativeOctaveOffsets
