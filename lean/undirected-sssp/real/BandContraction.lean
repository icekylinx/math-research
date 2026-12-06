import OriginalSSSP
import SSSP.ZeroContraction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! Contracting short tree components. Lifting a simple quotient path uses
each fiber at most once. The total additive loss is bounded by the total
number of original sites times the contraction threshold. -/
namespace UndirectedSSSP.BandContraction
open scoped NNReal
open OriginalOutput (Graph OriginalWalk Incident)
open Bottleneck (Path)
open PathBound (Trace)
variable {V C I : Type*} [DecidableEq V] [Fintype V] [DecidableEq C]
variable {g : Graph V ℝ≥0 I}

def fiber (q : V → C) (c : C) : Finset V := Finset.univ.filter (fun x => q x=c)

def small (g : Graph V ℝ≥0 I) (q : V → C) (tau : ℝ≥0) (x y : V) : Prop :=
  q x=q y ∧ ∃ i w, Incident g i x w y ∧ w≤tau

omit [DecidableEq V] [Fintype V] [DecidableEq C] in
theorem in_fiber {q : V → C} {tau : ℝ≥0} {x y : V} {xs : List V}
    (p : Trace (small g q tau) x y xs) : ∀ v ∈ x::xs, q v=q x := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    intro v h
    rcases List.mem_cons.mp h with rfl | hv
    · rfl
    · exact (ih v hv).trans e.1.symm

omit [DecidableEq V] [Fintype V] [DecidableEq C] in
theorem price {q : V → C} {tau : ℝ≥0} {x y : V} {xs : List V}
    (p : Trace (small g q tau) x y xs) :
    ∃ w, OriginalWalk g x y w ∧ w ≤ xs.length*tau := by
  induction p with
  | nil => exact ⟨0,.nil,by simp⟩
  | @cons x z y zs edge _ ih =>
    obtain ⟨_,i,a,inc,cheap⟩ := edge
    obtain ⟨w,path,h⟩ := ih
    have first : OriginalWalk g x z a := by
      simpa only [zero_add] using OriginalOutput.Walk.snoc
        (OriginalOutput.Walk.nil (g := g) (source := x) (allow := fun _ _ _ => True)) inc trivial
    refine ⟨a+w,first.append path,?_⟩
    simp only [List.length_cons,Nat.cast_add_one,add_mul,one_mul]
    simpa [add_comm] using add_le_add cheap h

theorem fiber_price {q : V → C} {tau : ℝ≥0} {x y : V}
    (p : Path (small g q tau) x y) :
    ∃ w, OriginalWalk g x y w ∧ w ≤ (fiber q (q x)).card*tau := by
  obtain ⟨xs,t,nd⟩ := PathBound.simple p
  obtain ⟨w,path,cost⟩ := price t
  have inside : (x::xs).toFinset ⊆ fiber q (q x) := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,in_fiber t v (List.mem_toFinset.mp hv)⟩
  have bound := Finset.card_le_card inside
  rw [List.toFinset_card_of_nodup nd,List.length_cons] at bound
  have bound' : (xs.length : ℝ≥0) ≤ (fiber q (q x)).card := Nat.cast_le.mpr (by omega)
  exact ⟨w,path,cost.trans (mul_le_mul_of_nonneg_right bound' zero_le)⟩

/-- The tail list stores the projected heads, so simplicity and the number of
charged fibers can be read directly. -/
inductive Route (g : Graph C ℝ≥0 I) : C → C → ℝ≥0 → List C → Prop
  | nil (x) : Route g x x 0 []
  | cons {x y z w p i tail} (step : Incident g i x w y) (rest : Route g y z p tail) :
      Route g x z (w+p) (y::tail)

def units (q : V → C) (sites : List C) := (sites.map (fun c => (fiber q c).card)).sum

theorem lift {q : V → C} {tau : ℝ≥0}
    (connected : ∀ x y, q x=q y → Path (small g q tau) x y)
    {c d : C} {a : ℝ≥0} {xs : List C}
    (p : Route (ZeroContraction.projected q g) c d a xs) :
    ∀ x y, q x=c → q y=d →
      ∃ z, OriginalWalk g x y z ∧ z ≤ a + units q (c::xs)*tau := by
  induction p with
  | nil c =>
    intro x y hx hy
    obtain ⟨w,route,b⟩ := fiber_price (connected x y (hx.trans hy.symm))
    exact ⟨w,route,by simpa [units,hx] using b⟩
  | @cons c d e w p i xs step _ ih =>
    intro x y hx hy
    obtain ⟨u,v,hu,hv,inc⟩ := ZeroContraction.lift_edge g q step
    obtain ⟨f,first,fcheap⟩ := fiber_price (connected x u (hx.trans hu.symm))
    obtain ⟨s,last,scheap⟩ := ih v y hv hy
    refine ⟨f+w+s,(OriginalOutput.Walk.snoc first inc trivial).append last,?_⟩
    have split : units q (c::d::xs)=(fiber q c).card+units q (d::xs) := rfl
    rw [split,Nat.cast_add,add_mul]
    rw [hx] at fcheap
    simpa only [add_assoc,add_comm,add_left_comm] using add_le_add (add_le_add_right fcheap w) scheap

theorem budget (q : V → C) (xs : List C) (nd : xs.Nodup) :
    units q xs ≤ Fintype.card V := by
  classical
  have exact (ys : List C) (unique : ys.Nodup) :
      units q ys = (Finset.univ.filter (fun x : V => q x ∈ ys)).card := by
    induction ys with
    | nil => simp [units]
    | cons c cs ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
      let old := Finset.univ.filter (fun x : V => q x∈cs)
      have dis : Disjoint (fiber q c) old := Finset.disjoint_left.mpr (by
        intro v hf ho
        exact fresh ((Finset.mem_filter.mp hf).2 ▸ (Finset.mem_filter.mp ho).2))
      have union : Finset.univ.filter (fun x : V => q x∈c::cs)=fiber q c ∪ old := by
        ext x
        simp [fiber,old]
      rw [union,Finset.card_union_of_disjoint dis]
      change (fiber q c).card+units q cs=_
      rw [ih rest]
  rw [exact xs nd]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ


omit [DecidableEq C] in
theorem Route.snoc {g : Graph C ℝ≥0 I} {s x y : C} {w p : ℝ≥0} {i : I} {xs : List C}
    (r : Route g s x p xs) (e : Incident g i x w y) : Route g s y (p+w) (xs++[y]) := by
  induction r with
  | nil => simpa only [zero_add,add_zero,List.nil_append] using Route.cons e (Route.nil y)
  | cons edge _ ih => simpa only [add_assoc,List.cons_append] using Route.cons edge (ih e)

omit [DecidableEq C] in
theorem optimal_route {g : Graph C ℝ≥0 I} {s : C} {o : OriginalOutput.Output C ℝ≥0 I}
    (good : OriginalOutput.Valid g s o) {v : C} {d : ℝ≥0} (hv : o.label v=some d) :
    ∃ xs, Route g s v d xs ∧ (s::xs).Nodup := by
  have go (k : Nat) : ∀ (v : C) (d : ℝ≥0), o.rank v<k → o.label v=some d →
      ∃ xs, Route g s v d xs ∧ (s::xs).Nodup ∧ ∀ z∈s::xs, o.rank z≤o.rank v := by
    induction k with
    | zero => intro v d h; omega
    | succ k ih =>
      intro v d rank label
      by_cases atSource : v=s
      · subst v
        have eq := Option.some.inj (label.symm.trans good.sourceLabel)
        subst d
        exact ⟨[],.nil _,by simp,by simp⟩
      · obtain ⟨u,i,a,w,_,step,lu,hd,hr⟩ := good.tree atSource label
        obtain ⟨xs,r,nd,h⟩ := ih u a (by omega) lu
        have fresh : v ∉ s::xs := fun member => (not_le_of_gt hr) (h v member)
        have all : (s::xs)++[v]=s::(xs++[v]) := rfl
        refine ⟨xs++[v],hd ▸ r.snoc step,?_,?_⟩
        · rw [←all]
          refine List.nodup_append.mpr ⟨nd,by simp,?_⟩
          intro a ha b hb eq
          exact fresh ((eq.trans (List.mem_singleton.mp hb)) ▸ ha)
        · intro z mem
          rw [←all] at mem
          obtain here | last := List.mem_append.mp mem
          · exact (h z here).trans hr.le
          · exact List.mem_singleton.mp last ▸ (le_refl _)
  obtain ⟨xs,r,nd,_⟩ := go (o.rank v+1) v d (by omega) hv
  exact ⟨xs,r,nd⟩

theorem lifted_optimum {q : V → C} {tau : ℝ≥0}
    (connected : ∀ x y, q x=q y → Path (small g q tau) x y)
    (x y : V) (o : OriginalOutput.Output C ℝ≥0 I)
    (good : OriginalOutput.Valid (ZeroContraction.projected q g) (q x) o) {d : ℝ≥0}
    (label : o.label (q y)=some d) :
    ∃ z, OriginalWalk g x y z ∧ z ≤ d+Fintype.card V*tau := by
  obtain ⟨xs,r,nd⟩ := optimal_route good label
  obtain ⟨z,walk,cost⟩ := lift connected r x y rfl rfl
  have b : (units q (q x::xs) : ℝ≥0) ≤ Fintype.card V := Nat.cast_le.mpr (budget q _ nd)
  exact ⟨z,walk,cost.trans (add_le_add (le_refl d) (mul_le_mul_of_nonneg_right b zero_le))⟩

end UndirectedSSSP.BandContraction
