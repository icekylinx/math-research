import NativeMergeHierarchy
import Mathlib.Tactic.Linarith

/-! A permutation of the leaves of a unit-edge path need not be a cheap
order after a width change. In this order each pair of representatives is
exactly k apart. This example concerns the order requirement itself. -/
namespace UndirectedSSSP.NativeClippedOrderExample

def pairs (offset : Nat) (ls : List Nat) := ls.flatMap (fun i => [i,offset+i])

def gap (x y : Nat) := x-y+(y-x)

def walk : List Nat → Nat
  | [] | [_] => 0
  | a::b::xs => gap a b + walk (b::xs)

theorem mem (k : Nat) (xs : List Nat) (z : Nat) :
    z ∈ pairs k xs ↔ z∈xs ∨ ∃i∈xs,z=k+i := by
  simp only [pairs,List.mem_flatMap,List.mem_cons]
  aesop

theorem unique (k : Nat) (xs : List Nat) (distinct : xs.Nodup) (bound : ∀x∈xs,x<k) :
    (pairs k xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have small := bound x List.mem_cons_self
    have later (z) (h : z∈xs) := bound z (List.mem_cons_of_mem _ h)
    change (x::(k+x)::pairs k xs).Nodup
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons,mem,mem]
    refine ⟨?_,?_,ih rest later⟩
    · rintro (eq|h|⟨i,hi,eq⟩)
      · omega
      · exact fresh h
      · omega
    · rintro (h|⟨i,hi,eq⟩)
      · have := later _ h
        omega
      · exact fresh ((Nat.add_left_cancel eq) ▸ hi)

theorem roster (k : Nat) : (pairs k (List.range k)).Perm (List.range (2*k)) := by
  apply (List.perm_ext_iff_of_nodup (unique k _ List.nodup_range (fun _ h => List.mem_range.mp h)) List.nodup_range).mpr
  intro x
  simp only [mem,List.mem_range]
  constructor
  · rintro (yes|⟨i,h,rfl⟩) <;> omega
  · intro h
    by_cases below : x<k
    · exact .inl below
    · exact .inr ⟨x-k,by omega,by omega⟩

theorem prepend (x : Nat) (xs : List Nat) : walk xs≤walk (x::xs) := by
  cases xs with
  | nil => rfl
  | cons y ys => exact Nat.le_add_left _ _

theorem cost (k : Nat) (xs : List Nat) : k*xs.length≤walk (pairs k xs) := by
  induction xs with
  | nil => simp [pairs,walk]
  | cons x xs ih =>
    change k*(xs.length+1)≤gap x (k+x)+walk ((k+x)::pairs k xs)
    have jump : gap x (k+x)=k := by simp [gap]
    rw [jump,Nat.mul_add,Nat.mul_one]
    have h := prepend (k+x) (pairs k xs)
    omega

theorem unbounded (C : Nat) : ∃k, C*(2*k-1)<walk (pairs k (List.range k)) := by
  refine ⟨2*C+1,?_⟩
  have bound := cost (2*C+1) (List.range (2*C+1))
  rw [List.length_range] at bound
  have a : C*(2*(2*C+1)-1)≤C*(2*(2*C+1)) := Nat.mul_le_mul_left _ (by omega)
  exact (a.trans_lt (by nlinarith : C*(2*(2*C+1))<(2*C+1)*(2*C+1))).trans_le bound

end UndirectedSSSP.NativeClippedOrderExample
