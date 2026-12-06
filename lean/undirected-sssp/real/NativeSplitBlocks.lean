import NativeSplitService
import SSSP.LocalCosts

/-! Consecutive dyadic blocks for split--findmin. Every global handle is
the row-major pair of a proxy handle and a physical slot. The lower block
has enough positions to pay the base cost of its one upper proxy. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitBlocks

open Accounting (bits)

def inner (h : Nat) := min h (bits h)
def outer (h : Nat) := h-inner h
abbrev Index (h : Nat) := Fin (2^h)
abbrev Block (h : Nat) := Index (outer h)
abbrev Slot (h : Nat) := Index (inner h)

theorem factor (h : Nat) : 2^(outer h)*2^(inner h)=2^h := by
  rw [←Nat.pow_add]
  exact congrArg (fun n : Nat => 2^n) (Nat.sub_add_cancel (min_le_left ..))

theorem capacity (h : Nat) : h≤2^(inner h) := by
  unfold inner
  rcases le_total h (bits h) with small | large
  · rw [min_eq_left small];exact Nat.lt_two_pow_self.le
  · rw [min_eq_right large];exact Nat.lt_log2_self.le

def block (i : Index h) : Block h :=
  ⟨i.val / 2^(inner h),(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [factor];exact i.isLt)⟩

def slot (i : Index h) : Slot h := ⟨i.val % 2^(inner h),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def embed (b : Block h) (s : Slot h) : Index h :=
  ⟨b.val*2^(inner h)+s.val,by
    have bound := Nat.mul_le_mul_right (2^(inner h)) b.isLt
    rw [Nat.succ_mul,factor] at bound
    have inside := s.isLt
    omega⟩

@[simp] theorem embed_parts (i : Index h) : embed (block i) (slot i)=i :=
  Fin.ext (Nat.div_add_mod' ..)

@[simp] theorem block_embed (b : Block h) (s : Slot h) : block (embed b s)=b := by
  apply Fin.ext
  change (b.val*2^(inner h)+s.val)/2^(inner h)=b.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt s.isLt,Nat.zero_add]

@[simp] theorem slot_embed (b : Block h) (s : Slot h) : slot (embed b s)=s := by
  apply Fin.ext
  change (b.val*2^(inner h)+s.val)%2^(inner h)=s.val
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt s.isLt]

def last (h : Nat) : Index h := ⟨2^h-1,by have := Nat.two_pow_pos h;omega⟩

def next (b : Index h) : Option (Index h) :=
  if bounded : b.val+1<2^h then some ⟨b.val+1,bounded⟩ else none

def depth : Nat → Nat → Nat
  | 0,h => h
  | k+1,h => depth k (inner h)

def descend : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => descend k (bits n)

theorem descend_mono (k : Nat) {a b : Nat} (bound : a≤b) : descend k a≤descend k b := by
  induction k generalizing a b with
  | zero => exact bound
  | succ k ih => exact ih (LocalCosts.bits_mono bound)

theorem depth_bound (k h : Nat) : depth k h≤descend k h := by
  induction k generalizing h with
  | zero => exact le_rfl
  | succ k ih => exact (ih (inner h)).trans (descend_mono k (min_le_right ..))

/-- The bottom exponent after three actual block choices is bounded by
the fourth bit-length in the paper's accounting convention. -/
theorem fourth (h : Nat) : depth 3 h≤Accounting.L (2^h) := by
  have first : h≤bits (2^h+2) := by
    have le := LocalCosts.bits_mono (Nat.le_add_right (2^h) 2)
    change (2^h).log2+1≤bits (2^h+2) at le
    rw [Nat.log2_two_pow] at le
    omega
  exact (depth_bound 3 h).trans (descend_mono 3 first)

end UndirectedSSSP.NativeSplitBlocks
