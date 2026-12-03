import LocalWords
import Mathlib.Data.List.NodupEquivFin

/-! Simultaneous Prim growth from all pivot vertices of a numbered graph.
A threshold component opened above its threshold stays at a single owner
and radius. All predicates below refer to actual selected input rows. -/
namespace UndirectedSSSP.OwnerPrim
open LocalArms
open OriginalSSSP (Edges)
open Bottleneck (Path)
open scoped NNReal
noncomputable section
variable {n m : Nat}

structure Row (n m : Nat) where
  tail : Fin n
  head : Fin n
  id : Fin m
  deriving DecidableEq

def rows (es : Edges n m) (active : Fin m → Bool) : List (Row n m) :=
  ((List.finRange m).filter active).flatMap (fun id =>
    [⟨(es.get id).left,(es.get id).right,id⟩,⟨(es.get id).right,(es.get id).left,id⟩])

theorem rows_iff (es : Edges n m) (active : Fin m → Bool) (d : Row n m) :
    d∈rows es active ↔ active d.id=true ∧ Uses es d.tail d.id d.head := by
  constructor
  · rintro h
    obtain ⟨i,inside,h⟩ := List.mem_flatMap.mp h
    have yes := (List.mem_filter.mp inside).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ⟨yes,_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨yes,_,rfl,rfl,.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨yes,e,look,_,ends⟩
    have eq : es.get d.id=e := Option.some.inj look
    subst e
    apply List.mem_flatMap.mpr
    refine ⟨d.id,List.mem_filter.mpr ⟨FiniteMetric.member_range _,yes⟩,?_⟩
    rcases ends with ⟨u,v⟩ | ⟨u,v⟩ <;> cases d <;>
      simp_all only [List.mem_cons,List.not_mem_nil,or_false,Row.mk.injEq,and_self,or_true,true_or]

structure State (n m : Nat) where
  seen : List (Fin n)
  parent : Fin n → Option (Fin n × Fin m)
  raw : Fin n → Datum n

def start (marked : Fin n → Bool) : State n m :=
  ⟨(List.finRange n).filter marked,fun _ => none,root⟩

def add (es : Edges n m) (s : State n m) (d : Row n m) : State n m :=
  ⟨s.seen++[d.head],Function.update s.parent d.head (some (d.tail,d.id)),
    Function.update s.raw d.head (grow (Price es d.id) (s.raw d.tail))⟩

def Eligible (s : State n m) (d : Row n m) : Prop := d.tail∈s.seen ∧ d.head∉s.seen
instance (s : State n m) (d : Row n m) : Decidable (Eligible s d) := inferInstanceAs (Decidable (_ ∧ _))

def pick (es : Edges n m) (active : Fin m → Bool) (s : State n m) : Option (Row n m) :=
  Geometry.cheapest (fun d => decide (Eligible s d)) (fun d => (es.get d.id).weight) (rows es active)

theorem picked {es : Edges n m} {active : Fin m → Bool} {s : State n m} {d : Row n m}
    (yes : pick es active s=some d) : d∈rows es active ∧ Eligible s d ∧
      ∀ e∈rows es active, Eligible s e → Price es d.id≤Price es e.id := by
  have sp := Geometry.cheapest_spec (fun e => decide (Eligible s e)) (fun e => (es.get e.id).weight) (rows es active)
  obtain ⟨inside,ok⟩ := sp.1 d yes
  refine ⟨inside,of_decide_eq_true ok,?_⟩
  intro e mem eligible
  obtain ⟨q,chosen,least⟩ := sp.2 e mem (decide_eq_true eligible)
  have same : d=q := Option.some.inj (yes.symm.trans chosen)
  subst q
  exact_mod_cast least

def pass (es : Edges n m) (active : Fin m → Bool) (s : State n m) :=
  match pick es active s with
  | none => s
  | some d => add es s d

def run (es : Edges n m) (active : Fin m → Bool) (marked : Fin n → Bool) : Nat → State n m
  | 0 => start marked
  | k+1 => pass es active (run es active marked k)

def cheap (es : Edges n m) (active : Fin m → Bool) (a : ℝ) (x y : Fin n) : Prop :=
  ∃ id, active id=true ∧ Uses es x id y ∧ Price es id≤a

theorem flip {es : Edges n m} {active : Fin m → Bool} {a : ℝ} {x y : Fin n}
    (e : cheap es active a x y) : cheap es active a y x := by
  obtain ⟨id,yes,inc,price⟩ := e
  exact ⟨id,yes,inc.reverse,price⟩

theorem frontier {es : Edges n m} {active : Fin m → Bool} {a : ℝ} (s : State n m) {x y : Fin n}
    (path : Path (cheap es active a) x y) (inside : x∈s.seen) (outside : y∉s.seen) :
    ∃d∈rows es active, Eligible s d ∧ Price es d.id≤a := by
  induction path with
  | nil => exact (outside inside).elim
  | @cons u v z edge _ ih =>
    by_cases next : v∈s.seen
    · exact ih next outside
    · obtain ⟨id,yes,inc,price⟩ := edge
      exact ⟨⟨u,v,id⟩,(rows_iff _ _ _).mpr ⟨yes,inc⟩,⟨inside,next⟩,price⟩

def sig (d : Datum n) := (d.owner,d.radius)

def Uniform (es : Edges n m) (active : Fin m → Bool) (s : State n m) : Prop :=
  ∀ (a : ℝ), 0≤a → ∀ x∈s.seen, ∀ y∈s.seen, Path (cheap es active a) x y →
    (a<(s.raw x).radius ∨ a<(s.raw y).radius) → sig (s.raw x)=sig (s.raw y)

theorem start_uniform (es : Edges n m) (active : Fin m → Bool) (marked : Fin n → Bool) :
    Uniform es active (start marked) := by
  intro a non _ _ _ _ _ high
  rcases high with h | h <;> exact (not_lt_of_ge non h).elim

theorem add_uniform {es : Edges n m} {active : Fin m → Bool} {s : State n m} {d : Row n m}
    (old : Uniform es active s) (take : pick es active s=some d) : Uniform es active (add es s d) := by
  obtain ⟨member,⟨tail,fresh⟩,best⟩ := picked take
  obtain ⟨enabled,named⟩ := (rows_iff _ _ _).mp member
  let t := Price es d.id
  let now := grow t (s.raw d.tail)
  have new_old (a : ℝ) (an : 0≤a) (z : Fin n) (sz : z∈s.seen)
      (link : Path (cheap es active a) d.head z)
      (high : a<now.radius ∨ a<(s.raw z).radius) : sig now=sig (s.raw z) := by
    obtain ⟨q,mem,front,pay⟩ := frontier s (Kruskal.reverse_path flip link) sz fresh
    have small : t≤a := (best _ mem front).trans pay
    have fromTail : Path (cheap es active a) d.tail z := .cons ⟨d.id,enabled,named,small⟩ link
    have high' : a<(s.raw d.tail).radius ∨ a<(s.raw z).radius := by
      rcases high with h | h
      · change a<max t (s.raw d.tail).radius at h
        exact .inl ((lt_max_iff.mp h).resolve_left (not_lt_of_ge small))
      · exact .inr h
    have eq := old a an d.tail tail z sz fromTail high'
    have eqr : (s.raw d.tail).radius=(s.raw z).radius := congrArg Prod.snd eq
    have over : a<(s.raw d.tail).radius := high'.elim id (fun h => eqr ▸ h)
    have raw : sig now=sig (s.raw d.tail) := by
      change ((s.raw d.tail).owner,max t (s.raw d.tail).radius)=_
      rw [max_eq_right (small.trans over.le)]
      rfl
    exact raw.trans eq
  intro a an x hx y hy path high
  simp only [add,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · have nx : x≠d.head := fun eq => fresh (eq ▸ hx)
    have ny : y≠d.head := fun eq => fresh (eq ▸ hy)
    simp only [add,Function.update_of_ne nx,Function.update_of_ne ny] at high ⊢
    exact old a an x hx y hy path high
  · have nx : x≠d.head := fun eq => fresh (eq ▸ hx)
    simp only [add,Function.update_self,Function.update_of_ne nx] at high ⊢
    exact (new_old a an x hx (Kruskal.reverse_path flip path) high.symm).symm
  · have ny : y≠d.head := fun eq => fresh (eq ▸ hy)
    simp only [add,Function.update_self,Function.update_of_ne ny] at high ⊢
    exact new_old a an y hy path high
  · rfl

theorem run_uniform (es : Edges n m) (active : Fin m → Bool) (marked : Fin n → Bool) (k : Nat) :
    Uniform es active (run es active marked k) := by
  induction k with
  | zero => exact start_uniform _ _ _
  | succ k ih =>
    change Uniform es active (pass es active (run es active marked k))
    unfold pass
    split <;> rename_i h
    · exact ih
    · exact add_uniform ih h

end
end UndirectedSSSP.OwnerPrim
