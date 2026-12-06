import Bottleneck
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Turning bottleneck reachability into a short physical witness by erasing
closed subwalks. No input weight is sorted or rounded by this argument. -/
namespace UndirectedSSSP.PathBound
open UndirectedSSSP.Bottleneck

variable {V : Type u}

/-- The list records each head, in order, after the initial vertex. -/
inductive Trace (r : V → V → Prop) : V → V → List V → Prop
  | nil (x) : Trace r x x []
  | cons {x y z xs} : r x y → Trace r y z xs → Trace r x z (y::xs)

theorem suffix {r : V → V → Prop} {x y v : V} {xs : List V}
    (p : Trace r x y xs) (hv : v ∈ x :: xs) :
    ∃ ys, Trace r v y ys ∧ (v::ys).Sublist (x::xs) := by
  induction p with
  | nil x =>
    have h : v = x := by simpa using hv
    subst v
    exact ⟨[],.nil _,List.Sublist.refl _⟩
  | @cons x z y zs step tail ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · exact ⟨z::zs,.cons step tail,List.Sublist.refl _⟩
    · obtain ⟨ys,t,sub⟩ := ih h
      exact ⟨ys,t,sub.cons _⟩

theorem simple {r : V → V → Prop} {x y : V} (p : Path r x y) :
    ∃ xs, Trace r x y xs ∧ (x::xs).Nodup := by
  classical
  induction p with
  | nil => exact ⟨[],.nil _,by simp⟩
  | @cons x z y e _ ih =>
    obtain ⟨xs,t,d⟩ := ih
    by_cases h : x ∈ z::xs
    · obtain ⟨ys,u,sub⟩ := suffix t h
      exact ⟨ys,u,d.sublist sub⟩
    · exact ⟨z::xs,.cons e t,List.nodup_cons.mpr ⟨h,d⟩⟩

inductive Weighted (edge : V → ℝ → V → Prop) : V → V → ℝ → Prop
  | nil (x) : Weighted edge x x 0
  | cons {x y z w s} : edge x w y → Weighted edge y z s → Weighted edge x z (w+s)

theorem trace_cost {edge : V → ℝ → V → Prop} {a : ℝ} {x y : V} {xs : List V}
    (p : Trace (Below edge a) x y xs) :
    ∃ cost, Weighted edge x y cost ∧ cost ≤ xs.length * a := by
  induction p with
  | nil x => exact ⟨0,.nil _,by simp⟩
  | cons e _ ih =>
    obtain ⟨w,hw,ha⟩ := e
    obtain ⟨cost,path,bound⟩ := ih
    refine ⟨w+cost,.cons hw path,?_⟩
    simp only [List.length_cons,Nat.cast_add_one,add_mul,one_mul]
    linarith

/-- Fewer edges than the total number of vertices suffice, at arbitrary
nonnegative threshold and with a concrete walk in the original relation. -/
theorem short_route {edge : V → ℝ → V → Prop} {a : ℝ} (nonnegative : 0 ≤ a)
    (vertices : List V) (all : ∀ v, v ∈ vertices) {x y : V}
    (p : Path (Below edge a) x y) :
    ∃ cost, Weighted edge x y cost ∧ cost ≤ (vertices.length-1 : Nat)*a := by
  obtain ⟨xs,t,d⟩ := simple p
  obtain ⟨cost,walk,bound⟩ := trace_cost t
  have sub : x::xs ⊆ vertices := fun ⦃v⦄ _ => all v
  have count := (List.subperm_of_subset d sub).length_le
  simp only [List.length_cons] at count
  have n : xs.length ≤ vertices.length-1 := by omega
  exact ⟨cost,walk,bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) nonnegative)⟩

end UndirectedSSSP.PathBound
