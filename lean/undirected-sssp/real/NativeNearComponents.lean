import NativeLocalFastStage
import NativeRadialSCC
import BusinessIndex

/-! Real near components for the local shell traversal. Every physical site
precomputes the factor-squared product by doubling. Each input row is then
read once, and both orientations of an accepted row retain its original ID. -/
noncomputable section
namespace UndirectedSSSP.NativeNearComponents

open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalArms (Uses)
open NativeRadialEnvelope (Link Directed)
open Bottleneck (Path)
variable {n m : Nat}

def twice : Nat → ℝ≥0 → ℝ≥0
  | 0,x => x
  | p+1,x => let y := twice p x; y+y

theorem twice_eq (p : Nat) (x : ℝ≥0) : twice p x=2^p*x := by
  induction p with
  | zero => simp [twice]
  | succ p ih => rw [twice,ih,pow_succ]; ring

structure Input (n m : Nat) where
  es : Edges n m
  radius : Vector ℝ≥0 n
  macros : Vector Bool m
  exponent : Nat

variable (q : Input n m)

abbrev r (x : Fin n) := q.radius.get x
abbrev k := (2:ℝ≥0)^q.exponent

def ids : List (Fin m) :=
  let scaled := q.radius.map (twice (2*q.exponent))
  (List.finRange m).filter (fun i =>
    let x := (q.es.get i).left
    let y := (q.es.get i).right
    !q.macros.get i && decide (0<r q x ∧ 0<r q y ∧ r q x≤scaled.get y ∧ r q y≤scaled.get x))

theorem selected (i : Fin m) : i∈ids q ↔ q.macros.get i=false ∧
    NativeGrid.joined (r q) (k q) (q.es.get i).left (q.es.get i).right := by
  have read (x : Fin n) : (q.radius.map (twice (2*q.exponent))).get x=(k q)^2*r q x := by
    rw [show (q.radius.map (twice (2*q.exponent))).get x=twice (2*q.exponent) (r q x) from Vector.getElem_map _ x.isLt,
      twice_eq,Nat.mul_comm,pow_mul]
  simp only [ids,List.mem_filter,FiniteMetric.member_range,true_and,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,read,NativeGrid.joined]

def ends (i : Fin m) : List (Link n m) :=
  let e := q.es.get i
  [⟨e.left,e.right,0,.physical (i,false)⟩,⟨e.right,e.left,0,.physical (i,true)⟩]

def links := (ids q).flatMap (ends q)

theorem link_count : (links q).length≤2*m := by
  have len (xs : List (Fin m)) : (xs.flatMap (ends q)).length=2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ends,List.flatMap_cons,ih]; omega
  apply (len (ids q)).le.trans
  exact Nat.mul_le_mul_left 2 ((List.length_filter_le ..).trans_eq (List.length_finRange (n:=m)))

theorem directed (x y : Fin n) : Directed (links q) x y ↔
    ∃i,Uses q.es x i y ∧ q.macros.get i=false ∧ NativeGrid.joined (r q) (k q) x y := by
  constructor
  · rintro ⟨e,mem,src,dst⟩
    obtain ⟨i,kept,orientation⟩ := List.mem_flatMap.mp mem
    obtain ⟨radial,close⟩ := (selected q i).mp kept
    rcases List.mem_cons.mp orientation with rfl | tail
    · exact ⟨i,⟨_,rfl,rfl,.inl ⟨src,dst⟩⟩,radial,src ▸ dst ▸ close⟩
    · obtain rfl := List.mem_singleton.mp tail
      exact ⟨i,⟨_,rfl,rfl,.inr ⟨dst,src⟩⟩,radial,src ▸ dst ▸ ⟨close.2.1,close.1,close.2.2.2,close.2.2.1⟩⟩
  · rintro ⟨i,⟨e,read,_,ways⟩,radial,close⟩
    obtain rfl := Option.some.inj read
    rcases ways with ⟨a,b⟩ | ⟨a,b⟩
    · subst x; subst y
      exact ⟨_,List.mem_flatMap.mpr ⟨i,(selected q i).mpr ⟨radial,close⟩,List.mem_cons_self⟩,rfl,rfl⟩
    · subst x; subst y
      exact ⟨_,List.mem_flatMap.mpr ⟨i,(selected q i).mpr ⟨radial,close.2.1,close.1,close.2.2.2,close.2.2.1⟩,
        List.mem_cons_of_mem _ List.mem_cons_self⟩,rfl,rfl⟩

abbrev parts := NativeRadialSCC.components (links q)
abbrev Block := Fin (parts q).1
abbrev block (x : Fin n) := (parts q).2.owner.get x

theorem mirror {x y} (e : Directed (links q) x y) : Directed (links q) y x := by
  obtain ⟨i,inc,rad,c⟩ := (directed q x y).mp e
  exact (directed q y x).mpr ⟨i,inc.reverse,rad,c.2.1,c.1,c.2.2.2,c.2.2.1⟩

theorem same (x y : Fin n) : block q x=block q y ↔ Path (Directed (links q)) x y := by
  rw [NativeRadialSCC.exact_classes]
  exact ⟨And.left,fun p => ⟨p,Kruskal.reverse_path (mirror q) p⟩⟩

theorem adjacent {x y} (e : Directed (links q) x y) : block q x=block q y :=
  (same q x y).mpr (.cons e (.nil _))

def groups := BusinessIndex.bucketed (fun x => some (block q x)) (List.finRange n)

theorem member (a : Block q) (x : Fin n) : x∈(groups q).get a ↔ block q x=a := by
  rw [groups,BusinessIndex.bucketed_at]
  simp only [List.mem_filter,FiniteMetric.member_range,true_and,decide_eq_true_eq,Option.some.injEq]

private theorem mass {α : Type*} {c : Nat} (f : α → Fin c) (xs : List α) :
    (∑ a : Fin c,(xs.filter (fun x => decide (f x=a))).length)=xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have each (a : Fin c) : ((x::xs).filter (fun y => decide (f y=a))).length=
        (if f x=a then 1 else 0)+(xs.filter (fun y => decide (f y=a))).length := by
      by_cases eq : f x=a <;> simp [eq,Nat.add_comm]
    simp only [each,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Nat.add_comm]

theorem total : (∑ a : Block q,((groups q).get a).length)=n := by
  simp only [groups,BusinessIndex.bucketed_at,Option.some.injEq]
  exact (mass (block q) (List.finRange n)).trans List.length_finRange

theorem graph_work : NativeRadialSCC.traversalWork (links q)≤4*m+6*n := by
  have cap := NativeRadialSCC.traversalWork_le (links q)
  have rows := link_count q
  omega

def minimum (a : Block q) : Fin n :=
  (Geometry.cheapest (fun _ => true) (r q) ((groups q).get a)).getD ((parts q).2.roots.get a)

theorem minimum_spec (a : Block q) : block q (minimum q a)=a ∧ ∀ x,block q x=a → r q (minimum q a)≤r q x := by
  let z := (parts q).2.roots.get a
  have root : block q z=a := (NativeRadialSCC.valid (links q)).root a
  let ls := (groups q).get a
  have rst := (Geometry.cheapest_spec (fun _ => true) (r q) ls)
  obtain ⟨v,found,_⟩ := rst.2 z ((member q a z).mpr root) rfl
  have eq : minimum q a=v := by simp [minimum,show Geometry.cheapest (fun _ => true) (r q) ((groups q).get a)=some v from found]
  rw [eq]
  refine ⟨(member q a v).mp (rst.1 v found).1,?_⟩
  intro x hx
  obtain ⟨w,hit,least⟩ := rst.2 x ((member q a x).mpr hx) rfl
  exact Option.some.inj (found.symm.trans hit) ▸ least

end UndirectedSSSP.NativeNearComponents
