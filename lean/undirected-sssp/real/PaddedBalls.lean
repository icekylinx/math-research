import DictionaryFailures
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Padding on an original weighted path for balls grown in the remaining
induced graph, with exact open/closed treatment of the flagged annulus. -/
namespace UndirectedSSSP.PaddedBalls
open UndirectedSSSP.PathBound (Weighted)
open UndirectedSSSP.DictionaryFailures (append_walk)
variable {V : Type u} {edge : V → ℝ → V → Prop}

def on (edge : V → ℝ → V → Prop) (r : V → Prop) (x : V) (w : ℝ) (y : V) :=
  r x ∧ edge x w y ∧ r y

theorem reverse_walk (symm : ∀ {x w y}, edge x w y → edge y w x)
    {x y : V} {cost : ℝ} (p : Weighted edge x y cost) : Weighted edge y x cost := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    have p := append_walk ih (Weighted.cons (symm e) (.nil _))
    simpa only [add_zero,add_comm] using p

def ball (edge : V → ℝ → V → Prop) (r : V → Prop) (c : V) (a : ℝ) (v : V) : Prop :=
  r c ∧ r v ∧ ∃ w, Weighted (on edge r) c v w ∧ w ≤ a

theorem transport {r : V → Prop} {c x y : V} {a b p : ℝ} (hx : ball edge r c a x)
    (hy : r y) (path : Weighted (on edge r) x y p) (length : p ≤ b) :
    ball edge r c (a+b) y := by
  obtain ⟨hc,_,w,pre,hw⟩ := hx
  exact ⟨hc,hy,w+p,append_walk pre path,by linarith⟩

def flagged (edge : V → ℝ → V → Prop) (r : V → Prop) (c : V) (a d : ℝ) (x : V) : Prop :=
  ball edge r c (a+2*d) x ∧ ¬ball edge r c a x

/-- At the first removed piece meeting a short path, one endpoint's being
unflagged places both endpoints inside the piece. Prefix and suffix are the
parts of that same original path on either side of the first point of contact. -/
theorem first_contact (symm : ∀ {x w y}, edge x w y → edge y w x)
    {r : V → Prop} {c x z y : V} {a delta p q : ℝ} (rx : r x) (ry : r y)
    (left : Weighted (on edge r) x z p) (right : Weighted (on edge r) z y q)
    (nonnegative : 0 ≤ q) (short : p+q ≤ delta)
    (hit : ball edge r c (a+delta) z) (clear : ¬flagged edge r c a delta x)
    (dpos : 0 ≤ delta) :
    ball edge r c (a+delta) x ∧ ball edge r c (a+delta) y := by
  have back := reverse_walk (edge := on edge r) (fun ⟨hx,e,hy⟩ => ⟨hy,symm e,hx⟩) left
  have outer := transport hit rx back (show p ≤ delta by linarith)
  have outX : ball edge r c (a+2*delta) x := by
    convert outer using 1; ring
  have inner : ball edge r c a x := Classical.byContradiction (fun no => clear ⟨outX,no⟩)
  exact ⟨transport inner rx (.nil _) dpos,transport inner ry (append_walk left right) short⟩

/-- A growth step failing the annulus test increases the inner mass by
at least its current 1/d fraction. At most d(1+floor(log₂ M)) steps suffice. -/
theorem thin_annulus (mass : Nat → Nat) (mono : Monotone mass) {d M : Nat}
    (hd : 0 < d) (initial : 0 < mass 0) (bounded : ∀ i, mass i ≤ M) :
    ∃ i < d*(M.log2+1), d*(mass (i+1)-mass i) ≤ mass i := by
  by_contra! fail
  let limit := d*(M.log2+1)
  have rate {i} (hi : i < limit) : d*mass i+mass i ≤ d*mass (i+1) := by
    have h := fail i hi
    have grow := mono (Nat.le_succ i)
    have eq : d*(mass (i+1)-mass i)+d*mass i=d*mass (i+1) := by
      rw [←Nat.mul_add,Nat.sub_add_cancel grow]
    omega
  have double (s : Nat) (room : s+d ≤ limit) : 2*mass s ≤ mass (s+d) := by
    have bound (k : Nat) (hk : k ≤ d) : d*mass s+k*mass s ≤ d*mass (s+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have prev := ih (by omega)
        have nxt := rate (show s+k < limit by omega)
        have mon : mass s ≤ mass (s+k) := mono (by omega)
        rw [Nat.succ_mul]
        change d*mass s+(k*mass s+mass s) ≤ d*mass (s+k+1)
        omega
    apply Nat.le_of_mul_le_mul_left _ hd
    simpa [two_mul,Nat.mul_add] using bound d (Nat.le_refl _)
  have grow (j : Nat) (hj : j ≤ M.log2+1) : 2^j ≤ mass (d*j) := by
    induction j with
    | zero =>
      simp only [pow_zero, Nat.mul_zero]
      omega
    | succ j ih =>
      have prior := ih (by omega)
      have room : d*(j+1) ≤ limit := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at room ⊢
      have b := double (d*j) room
      rw [Nat.pow_succ]
      omega
  have a := grow (M.log2+1) (Nat.le_refl _)
  have b := bounded (d*(M.log2+1))
  have c := Nat.lt_log2_self (n := M)
  omega

end UndirectedSSSP.PaddedBalls
