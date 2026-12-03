import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Batched reporting in a linking heap. Two distinct children of every node
of degree at least r+3 have degree at least r. Unique parents make this
a two-to-one bound on the global degree tail. All bounds are integral. -/
namespace UndirectedSSSP.HeapTail
open Finset
variable {V : Type*} [DecidableEq V]

structure Heap (V : Type*) [DecidableEq V] where
  live : Finset V
  children : V → List V
  owner : V → Option V
  inside : ∀ x ∈ live, ∀ y ∈ children x, y ∈ live
  owned : ∀ x ∈ live, ∀ y ∈ children x, owner y = some x
  distinct : ∀ x ∈ live, (children x).Nodup
  linkOrder : ∀ x ∈ live, ∀ j : Fin (children x).length,
    j.val ≤ (children ((children x).get j)).length+1

def degree (s : Heap V) (x : V) := (s.children x).length
def high (s : Heap V) (r : Nat) := s.live.filter (fun x => r ≤ degree s x)
def h (s : Heap V) (r : Nat) := (high s r).card

theorem antitone (s : Heap V) {r t : Nat} (rt : r≤t) : h s t ≤ h s r := by
  apply card_le_card
  intro x hx
  obtain ⟨live,large⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨live,rt.trans large⟩

theorem halves (s : Heap V) (r : Nat) : 2*h s (r+3) ≤ h s r := by
  let pairs := (high s (r+3)) ×ˢ (univ : Finset (Fin 2))
  let pick := fun (p : V × Fin 2) => ((s.children p.1)[r+1+p.2.val]?).getD p.1
  have info (p : V × Fin 2) (hp : p∈pairs) :
      ∃ j : Fin (s.children p.1).length,
      j.val=r+1+p.2.val ∧ pick p=(s.children p.1).get j ∧
        s.owner (pick p)=some p.1 ∧ pick p ∈ high s r := by
    obtain ⟨hl,lg⟩ := mem_filter.mp (mem_product.mp hp).1
    change r+3 ≤ (s.children p.1).length at lg
    let j : Fin (s.children p.1).length := ⟨r+1+p.2.val, by have := p.2.isLt; omega⟩
    have get : pick p=(s.children p.1).get j := by
      simp [pick,j,List.getElem?_eq_getElem (show r+1+p.2.val<(s.children p.1).length from j.isLt)]
    have mem := List.get_mem (s.children p.1) j
    have deg := s.linkOrder _ hl j
    refine ⟨j,rfl,get,get ▸ s.owned _ hl _ mem,?_⟩
    rw [get]
    apply mem_filter.mpr
    refine ⟨s.inside _ hl _ mem,?_⟩
    change r ≤ (s.children ((s.children p.1).get j)).length
    change r+1+p.2.val ≤ _+1 at deg
    omega
  have count := card_le_card_of_injOn (s := pairs) (t := high s r) pick
    (fun p hp => by obtain ⟨_,_,_,_,good⟩ := info p hp; exact good) (by
      intro p hp q hq eq
      obtain ⟨i,ip,yi,opi,_⟩ := info p hp
      obtain ⟨j,jq,yj,opj,_⟩ := info q hq
      have owners : p.1=q.1 := Option.some.inj (opi.symm.trans ((congrArg s.owner eq).trans opj))
      obtain ⟨x,b⟩ := p
      obtain ⟨y,c⟩ := q
      change x=y at owners
      subst y
      have both : (s.children x).get i=(s.children x).get j := yi.symm.trans (eq.trans yj)
      have same := ((s.distinct x (mem_filter.mp (mem_product.mp hp).1).1).get_inj_iff).mp both
      have ib := congrArg Fin.val same
      have bc : b.val=c.val := by change i.val=r+1+b.val at ip; change j.val=r+1+c.val at jq; omega
      exact Prod.ext rfl (Fin.ext bc))
  simpa [pairs,h,Nat.mul_comm] using count

theorem exponential (s : Heap V) (j : Nat) : 2^j*h s (3*j) ≤ s.live.card := by
  induction j with
  | zero => simp [h,high]
  | succ j ih =>
    have step := Nat.mul_le_mul_left (2^j) (halves s (3*j))
    calc
      _ = 2^j*(2*h s (3*j+3)) := by simp [pow_succ,Nat.mul_assoc,Nat.mul_add]
      _ ≤ 2^j*h s (3*j) := step
      _ ≤ _ := ih

def blockSum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => f a + f (a+1) + f (a+2) + blockSum f (a+3) j

theorem upper_tail (s : Heap V) (a j : Nat) : blockSum (h s) a j ≤ 6*h s a := by
  induction j generalizing a with
  | zero => simp [blockSum]
  | succ j ih =>
    have one := antitone s (show a≤a+1 by omega)
    have two := antitone s (show a≤a+2 by omega)
    have three := halves s a
    have rest := ih (a+3)
    simp only [blockSum]
    omega


def countAt (k : Finset V) (d : V → Nat) (a : Nat) := (k.filter (fun v => a≤d v)).card

omit [DecidableEq V] in
theorem count_sum (k : Finset V) (d : V → Nat) (a : Nat) :
    countAt k d a=k.sum (fun v => if a≤d v then 1 else 0) := by
  simp [countAt,← Finset.sum_filter]

omit [DecidableEq V] in
theorem windows (k : Finset V) (d : V → Nat) (a j : Nat) :
    blockSum (countAt k d) a j=k.sum (fun v => min (3*j) (d v+1-a)) := by
  induction j generalizing a with
  | zero => simp [blockSum]
  | succ j ih =>
    rw [blockSum,ih,count_sum,count_sum,count_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> omega

theorem block_mono {f g : Nat → Nat} (le : ∀ r, f r≤g r) (a j : Nat) :
    blockSum f a j ≤ blockSum g a j := by
  induction j generalizing a with
  | zero => exact le_refl _
  | succ j ih =>
    simp only [blockSum]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le a) (le _)) (le _)) (ih _)

theorem degree_sum (s : Heap V) (k : Finset V) (live : k⊆s.live) (pos : 0<k.card) :
    k.sum (degree s) ≤ (3*((s.live.card/k.card).log2+1)+6)*k.card := by
  let q := (s.live.card/k.card).log2+1
  have power : s.live.card < 2^q*k.card :=
    (Nat.div_lt_iff_lt_mul pos).mp Nat.lt_log2_self
  have hq : h s (3*q) ≤ k.card := by
    have fromHeap := exponential s q
    by_contra! bad
    have big := Nat.mul_le_mul_left (2^q) (Nat.le_of_lt bad)
    omega
  let j := k.sup (degree s)+1
  let a := 3*q+1
  have paid := upper_tail s a j
  have small : h s a ≤ k.card := (antitone s (Nat.le_succ _)).trans hq
  have contain (r : Nat) : countAt k (degree s) r ≤ h s r := by
    apply card_le_card
    intro v h
    obtain ⟨hv,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨live hv,hd⟩
  have cost := block_mono contain a j
  rw [windows] at cost
  calc
    k.sum (degree s) ≤ k.sum (fun v => 3*q + min (3*j) (degree s v+1-a)) := by
      apply sum_le_sum
      intro v hv
      have bound : degree s v ≤ k.sup (degree s) := Finset.le_sup hv
      dsimp [a,j]
      omega
    _ = (3*q)*k.card + k.sum (fun v => min (3*j) (degree s v+1-a)) := by
      simp [sum_add_distrib,Nat.mul_comm]
    _ ≤ (3*q+6)*k.card := by
      rw [Nat.add_mul]
      omega

end UndirectedSSSP.HeapTail
