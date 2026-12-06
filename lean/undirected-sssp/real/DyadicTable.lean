import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local doubling tables, binary predecessor queries, and translation between
two unrelated positive grid origins using a single corrective comparison. -/
namespace UndirectedSSSP.DyadicTable

section Search
variable {D : Type u} [LinearOrder D]

/-- The input register accessor is constant-time for a materialized array.
The second output is the actual number of key comparisons executed. -/
def predecessor (value : Nat → D) (query : D) (lo width : Nat) : Nat × Nat :=
  if zero : width = 0 then (lo,0)
  else
    let k := (width+1)/2
    if value (lo+k) ≤ query then
      let result := predecessor value query (lo+k) (width-k)
      (result.1,result.2+1)
    else
      let result := predecessor value query lo (k-1)
      (result.1,result.2+1)
termination_by width
decreasing_by all_goals omega

theorem predecessor_spec (value : Nat → D) (query : D) (lo width : Nat)
    (start : value lo ≤ query) :
    let i := (predecessor value query lo width).1
    lo ≤ i ∧ i ≤ lo+width ∧ value i ≤ query ∧ (i=lo+width ∨ query < value (i+1)) := by
  induction width using Nat.strong_induction_on generalizing lo with
  | ind width ih =>
    rw [predecessor]
    split <;> rename_i z
    · subst width; simp [start]
    · dsimp only
      let k := (width+1)/2
      split <;> rename_i test
      · obtain ⟨lb,ub,price,done | next⟩ :=
          ih (width-k) (by dsimp [k];omega) (lo+k) test
        · exact ⟨by dsimp [k] at *;omega,by dsimp [k] at *;omega,price,.inl (by dsimp [k] at *;omega)⟩
        · exact ⟨by dsimp [k] at *;omega,by dsimp [k] at *;omega,price,.inr next⟩
      · obtain ⟨lb,ub,price,done | next⟩ :=
          ih (k-1) (by dsimp [k];omega) lo start
        · refine ⟨lb,by dsimp [k] at *;omega,price,.inr ?_⟩
          have eq : (predecessor value query lo (k-1)).1+1 = lo+k := by dsimp [k] at *; omega
          rw [show (width+1)/2=k from rfl,eq]
          exact lt_of_not_ge test
        · exact ⟨lb,by dsimp [k] at *;omega,price,.inr next⟩

theorem rightmost (value : Nat → D) (query : D) (lo width : Nat) (start : value lo ≤ query)
    (asc : Monotone value) {j : Nat} (bounded : j ≤ lo+width) (lower : value j ≤ query) :
    j ≤ (predecessor value query lo width).1 := by
  obtain ⟨_,_,_,endPos | next⟩ := predecessor_spec value query lo width start
  · omega
  · by_contra! h
    exact (not_lt_of_ge (le_trans (asc (by omega)) lower)) next

/-- Materialized-table access uses an integer array index. -/
def locate (a : Array D) (fallback query : D) (lo width : Nat) : Nat × Nat :=
  predecessor (fun i => a[i]?.getD fallback) query lo width

theorem reads_only_interval (f g : Nat → D) (query : D) (lo width : Nat)
    (same : ∀ i, lo ≤ i → i ≤ lo+width → f i = g i) :
    predecessor f query lo width = predecessor g query lo width := by
  induction width using Nat.strong_induction_on generalizing lo with
  | ind width ih =>
    conv_lhs => rw [predecessor]
    conv_rhs => rw [predecessor]
    by_cases empty : width = 0
    · simp [empty]
    · simp only [dif_neg empty,if_neg empty]
      rw [same (lo+(width+1)/2) (by omega) (by omega)]
      split
      · rw [ih (width-(width+1)/2) (by omega) (lo+(width+1)/2) (by
          intro i lb ub; apply same <;> omega)]
      · rw [ih ((width+1)/2-1) (by omega) lo (by
          intro i lb ub; apply same <;> omega)]

def bits (n : Nat) := if n=0 then 0 else n.log2+1

theorem half_bits {n k : Nat} (pos : 0 < n) (small : k ≤ n/2) : bits k + 1 ≤ bits n := by
  by_cases zk : k=0
  · simp [bits,zk,pos.ne']
  · have p : 2 ≤ n := by omega
    have kn := Nat.log2_self_le zk
    have lg : k.log2+1 ≤ n.log2 := (Nat.le_log2 pos.ne').2 (by rw [Nat.pow_succ]; omega)
    simp only [bits,if_neg zk,if_neg pos.ne']
    omega

theorem comparisons (value : Nat → D) (query : D) (lo width : Nat) :
    (predecessor value query lo width).2 ≤ bits width := by
  induction width using Nat.strong_induction_on generalizing lo with
  | ind width ih =>
    rw [predecessor]
    split <;> rename_i z
    · subst width; simp [bits]
    · dsimp only
      split
      · exact (Nat.add_le_add_right (ih _ (by omega) _) 1).trans (half_bits (by omega) (by omega))
      · exact (Nat.add_le_add_right (ih _ (by omega) _) 1).trans (half_bits (by omega) (by omega))

end Search

/-- Only addition is performed on the grid entries. -/
def table {D : Type u} [Add D] (base : D) : Nat → List D
  | 0 => [base]
  | j+1 => base :: table (base+base) j

@[simp] theorem table_length {D : Type u} [Add D] (base : D) (n : Nat) :
    (table base n).length = n+1 := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [table,ih]

theorem real_entries (base : ℝ) (n i : Nat) (hi : i ≤ n) :
    (table base n)[i]'(by simp;omega) = base*2^i := by
  induction n generalizing base i with
  | zero => have eq : i=0 := by omega
            subst i
            simp [table]
  | succ n ih =>
    cases i with
    | zero => simp [table]
    | succ i =>
      simp only [table,List.getElem_cons_succ]
      rw [ih _ _ (by omega),pow_succ]
      ring

def grid (base : ℝ) (i : Nat) := base*2^i

theorem shifted {a b : ℝ} {k : Nat} (left : grid a k ≤ b) (right : b < grid a (k+1))
    (j : Nat) : grid a (k+j) ≤ grid b j ∧ grid b j < grid a (k+j+1) := by
  have p : 0 < (2:ℝ)^j := pow_pos (by norm_num) _
  have l := mul_le_mul_of_nonneg_right left p.le
  have r := mul_lt_mul_of_pos_right right p
  constructor
  · simpa [grid,pow_add,mul_assoc] using l
  · simpa [grid,show k+j+1=k+1+j by omega,pow_add,mul_assoc] using r

/-- A predecessor recorded relative to the second origin localizes an
arbitrary price to two consecutive intervals of the first origin. -/
theorem one_comparison {a b x : ℝ} {k j : Nat} (base : grid a k ≤ b)
    (next : b < grid a (k+1)) (old : grid b j ≤ x) (oldNext : x < grid b (j+1)) :
    let i := if grid a (k+j+1) ≤ x then k+j+1 else k+j
    grid a i ≤ x ∧ x < grid a (i+1) := by
  have l := (shifted base next j).1.trans old
  have r := oldNext.trans (shifted base next (j+1)).2
  split <;> rename_i h
  · exact ⟨h,r⟩
  · exact ⟨l,lt_of_not_ge h⟩

end UndirectedSSSP.DyadicTable
