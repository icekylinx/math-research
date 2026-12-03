import Std

/-! The deterministic small-component marking rule for rooted forests. -/
namespace UndirectedSSSP.TreeMarks

inductive Forest (A : Type u) where
  | nil
  | node (label : A) (children siblings : Forest A)
deriving Repr

namespace Forest

def size : Forest A → Nat
  | .nil => 0
  | .node _ c s => 1 + c.size + s.size

def map (f : A → B) : Forest A → Forest B
  | .nil => .nil
  | .node a c s => .node (f a) (c.map f) (s.map f)

end Forest

/-- Sum of the components exposed upward at the roots of this forest. -/
def exposed : Forest (A × Bool) → Nat
  | .nil => 0
  | .node (_, true) _ s => exposed s
  | .node (_, false) c s => 1 + exposed c + exposed s

def countMarks : Forest (A × Bool) → Nat
  | .nil => 0
  | .node (_, b) c s => (if b then 1 else 0) + countMarks c + countMarks s

/-- The unmarked component rooted at any vertex has strictly fewer than k
vertices. The children of a marked vertex start distinct components. -/
def Small (k : Nat) : Forest (A × Bool) → Prop
  | .nil => True
  | .node (_, b) c s => (b = false → 1 + exposed c < k) ∧ Small k c ∧ Small k s

/-- A postorder pass. The second result is the exposed mass, which is available
without revisiting the output tree. Each input node receives one bit. -/
def mark (k : Nat) : Forest A → Forest (A × Bool) × Nat
  | .nil => (.nil, 0)
  | .node a c s =>
    let (c', mc) := mark k c
    let (s', ms) := mark k s
    if k ≤ 1 + mc then (.node (a,true) c' s', ms)
    else (.node (a,false) c' s', 1 + mc + ms)

/-- All four statements hold for exactly the same execution of mark. -/
theorem mark_spec (k : Nat) (f : Forest A) :
    let (t,r) := mark k f
    t.map Prod.fst = f ∧ exposed t = r ∧ Small k t ∧
      k * countMarks t + r ≤ f.size := by
  induction f with
  | nil => simp [mark, Forest.map, Forest.size, Small, exposed, countMarks]
  | node a c s hc hs =>
    generalize hec : mark k c = pc at hc ⊢
    generalize hes : mark k s = ps at hs ⊢
    obtain ⟨tc,mc⟩ := pc
    obtain ⟨ts,ms⟩ := ps
    obtain ⟨cs, cm, ck, cw⟩ := hc
    obtain ⟨ss, sm, sk, sw⟩ := hs
    simp only [mark, hec, hes]
    split <;> rename_i h
    · simp only [Forest.map, cs, ss, exposed, sm, Small, Bool.true_eq_false,
        false_implies, ck, sk, countMarks, if_true, Nat.mul_add, Nat.mul_one,
        Forest.size, true_and]
      omega
    · simp only [Forest.map, cs, ss, exposed, sm, cm, Small, ck, sk, countMarks,
        Bool.false_eq_true, if_false, Nat.zero_add, Nat.mul_add, Forest.size,
        true_implies, true_and, and_true]
      omega

/-- The rule purchases at most floor(n/k) marks. -/
theorem count_le (k : Nat) (hk : 0 < k) (f : Forest A) :
    countMarks (mark k f).1 ≤ f.size / k := by
  have h := (mark_spec k f).2.2.2
  apply (Nat.le_div_iff_mul_le hk).2
  rw [Nat.mul_comm]
  omega

end UndirectedSSSP.TreeMarks
