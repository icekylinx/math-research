import HeapTail
import SSSP.LocalCosts

/-! Integer accounting for physical batches on the tree of owner
occurrences. Population changes pay the entropy term. Each descent through a
light child also halves the static width, paying the constant per-ticket term. -/
namespace UndirectedSSSP.TransferAccounting
open Finset
open UndirectedSSSP.Accounting (bits)

theorem log_ratio {k p : Nat} (kpos : 0<k) (bound : k≤p) :
    k.log2+(p/k).log2≤p.log2 := by
  have ppos : 0<p := kpos.trans_le bound
  have qpos := Nat.div_pos bound kpos
  apply (Nat.le_log2 ppos.ne').mpr
  rw [Nat.pow_add]
  exact (Nat.mul_le_mul (Nat.log2_self_le kpos.ne') (Nat.log2_self_le qpos.ne')).trans
    (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self p k)

theorem halve {x y : Nat} (positive : 0<y) (thin : 2*y≤x) : y.log2+1≤x.log2 := by
  have xPos : 0<x := by omega
  apply (Nat.le_log2 xPos.ne').mpr
  rw [Nat.pow_succ,Nat.mul_comm]
  exact (Nat.mul_le_mul_left 2 (Nat.log2_self_le positive.ne')).trans thin

/-- Each snoc is an actual transfer of this ticket to a particular child
occurrence. Its population is the number of tickets entering that occurrence. -/
inductive Track : Nat → Nat → Nat → Nat → Nat → Nat → Type
  | start (p w : Nat) : Track p w p w 0 0
  | descend {p w old width fee moves} (path : Track p w old width fee moves)
      (new narrow : Nat) (pop : 0<new) (fits : new≤old) (used : 0<narrow) (light : 2*narrow≤width) :
      Track p w new narrow (fee+(old/new).log2) (moves+1)

theorem Track.budget {p w k width fee moves : Nat} (t : Track p w k width fee moves) :
    fee+k.log2≤p.log2 ∧ moves+width.log2≤w.log2 := by
  induction t with
  | start => simp
  | descend _ _ _ pop fits used light ih =>
    have a := log_ratio pop fits
    have b := halve used light
    omega

/-- Two pieces of one transfer can be reported separately; an additive
constant per affected entry absorbs this subdivision. -/
theorem small_part {x k : Nat} (pos : 0<x) (fits : x≤k) :
    x*(k.log2-x.log2)≤k+x := by
  have kp : 0<k := pos.trans_le fits
  have growth : 2^(k.log2-x.log2) < 2*(k/x+1) := by
    have old : x<2^(x.log2+1) := Nat.lt_log2_self
    have base : 2^x.log2≤x := Nat.log2_self_le pos.ne'
    have klog : 2^k.log2≤k := Nat.log2_self_le kp.ne'
    have order : x.log2≤k.log2 := (Nat.le_log2 kp.ne').mpr (base.trans fits)
    have cancel : 2^(k.log2-x.log2)*2^x.log2=2^k.log2 := by rw [←Nat.pow_add,Nat.sub_add_cancel order]
    have div : k<(k/x+1)*x := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have doubled : x<2*(2^x.log2) := by simpa only [pow_succ,Nat.mul_comm] using old
    have h := (klog.trans_lt div).trans_le (Nat.mul_le_mul_left (k/x+1) doubled.le)
    rw [←cancel] at h
    have bound : 2^(k.log2-x.log2)*2^x.log2 < (2*(k/x+1))*2^x.log2 := by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
    exact Nat.lt_of_mul_lt_mul_right bound
  have linear (j : Nat) : 2*j≤2^j := by
    cases j with
    | zero => decide
    | succ j =>
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
  have t := linear (k.log2-x.log2)
  have lim : k.log2-x.log2≤k/x+1 := by omega
  have paid := Nat.mul_le_mul_left x lim
  have floor := Nat.div_mul_le_self k x
  rw [Nat.mul_succ,Nat.mul_comm x (k/x)] at paid
  omega

theorem part_fee {x k p : Nat} (pos : 0<x) (sub : x≤k) (fits : k≤p) :
    x*(p/x).log2 ≤ x*(p.log2-k.log2) + (k+x) := by
  have hp := log_ratio pos (sub.trans fits)
  have kpos := pos.trans_le sub
  have kp : k.log2≤p.log2 := (Nat.le_log2 (kpos.trans_le fits).ne').mpr ((Nat.log2_self_le kpos.ne').trans fits)
  have xk : x.log2≤k.log2 := (Nat.le_log2 kpos.ne').mpr ((Nat.log2_self_le pos.ne').trans sub)
  have split : (p/x).log2 ≤ (p.log2-k.log2)+(k.log2-x.log2) := by omega
  have cost := Nat.mul_le_mul_left x split
  rw [Nat.mul_add] at cost
  exact cost.trans (Nat.add_le_add_left (small_part pos sub) _)

theorem two_batches (p a b : Nat) (fits : a+b≤p) :
    a*(p/a).log2+b*(p/b).log2 ≤ (a+b)*(p.log2-(a+b).log2)+3*(a+b) := by
  have one (x : Nat) (small : x≤a+b) :
      x*(p/x).log2≤x*(p.log2-(a+b).log2)+(a+b+x) := by
    by_cases empty : x=0
    · simp [empty]
    · exact part_fee (Nat.pos_of_ne_zero empty) small fits
  have left := one a (by omega)
  have right := one b (by omega)
  rw [Nat.add_mul]
  omega

end UndirectedSSSP.TransferAccounting
