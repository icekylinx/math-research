import SSSP.Accounting

namespace UndirectedSSSP.LocalCosts
open UndirectedSSSP.Accounting

structure Work where
  offers : Nat
  tickets : Nat
  receivers : Nat

def size (w : Work) := w.tickets + w.receivers
def charge (w : Work) := w.offers + size w * bits (2 + size w)

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b := by
  cases a with
  | zero =>
    have h0 : bits 0 = 1 := by simp [bits, Nat.log2_zero]
    rw [h0]
    exact bits_pos b
  | succ a =>
    have ap : a + 1 ≠ 0 := by omega
    have bp : b ≠ 0 := by omega
    have hh := Nat.le_trans (Nat.log2_self_le ap) h
    exact Nat.succ_le_succ ((Nat.le_log2 bp).2 hh)

/-- There is no multiplicative local-size fee on the sum of input writes. -/
theorem summed (ws : List Work) (bound : Nat) (fits : ∀ w ∈ ws, size w ≤ bound) :
    (ws.map charge).sum ≤ (ws.map Work.offers).sum +
      (ws.map size).sum * bits (2+bound) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := fits w (by simp)
    have htail := ih (fun x hx => fits x (by simp [hx]))
    have hlocal := Nat.mul_le_mul_left (size w)
      (bits_mono (show 2 + size w ≤ 2 + bound by omega))
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, charge]
    omega

end UndirectedSSSP.LocalCosts
