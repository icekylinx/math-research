import NativeNearTables

/-! Common unit-octave tables for components of an undirected graph of
positive grids. A member's internal octave span is charged once in its
component. A crossing adds one fixed allowance, independent of the two
local ranks of its physical witnesses. -/
noncomputable section
namespace UndirectedSSSP.NativeClassSpans
open scoped NNReal BigOperators
open NativeRadialEnvelope (Link Directed)
open PathBound (Trace)
variable {n m : Nat}
structure Input (n m : Nat) where
  edges : List (Link n m)
  base : Vector ℝ≥0 n
  span : Vector Nat n
  jump : Nat
variable (q : Input n m)
abbrev parts := NativeRadialSCC.components q.edges
abbrev Block := Fin (parts q).1
abbrev block (x : Fin n) := (parts q).2.owner.get x

def groups := BusinessIndex.bucketed (fun x => some (block q x)) (List.finRange n)

theorem member (c : Block q) (x : Fin n) : x∈(groups q).get c ↔ block q x=c := by
  rw [groups,BusinessIndex.bucketed_at]
  simp only [List.mem_filter,FiniteMetric.member_range,true_and,decide_eq_true_eq,Option.some.injEq]

def roots :=
  let groups := groups q
  let fallback := (parts q).2.roots
  let b := q.base
  Vector.ofFn (fun c : Block q => (Geometry.cheapest (fun _ => true) b.get (groups.get c)).getD (fallback.get c))

theorem minimum (c : Block q) : block q ((roots q).get c)=c ∧ ∀x,block q x=c → q.base.get ((roots q).get c)≤q.base.get x := by
  let choice := Geometry.cheapest (fun _ : Fin n => true) q.base.get ((groups q).get c)
  have least := Geometry.cheapest_spec (fun _ : Fin n => true) q.base.get ((groups q).get c)
  let u := (parts q).2.roots.get c
  obtain ⟨v,hit,_⟩ := least.2 u ((member q c u).mpr ((NativeRadialSCC.valid q.edges).root c)) rfl
  have read : (roots q).get c=v := by
    rw [roots,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt,hit]; rfl
  rw [read]
  refine ⟨(member q c v).mp (least.1 v hit).1,?_⟩
  intro x hx
  obtain ⟨v',ok,low⟩ := least.2 x ((member q c x).mpr hx) rfl
  exact Option.some.inj (hit.symm.trans ok) ▸ low

abbrev bottom (c : Block q) := q.base.get ((roots q).get c)
def allowance (x : Fin n) := q.span.get x+q.jump

def height :=
  let buckets := groups q
  let localWidth := q.span
  let jump := q.jump
  Vector.ofFn (fun c : Block q => ((buckets.get c).map (fun x => localWidth.get x+jump)).sum)

def tables :=
  let low := roots q
  let ws := height q
  let b := q.base
  Vector.ofFn (fun c : Block q => (NativeNearTables.prices 1 (ws.get c+1) (b.get (low.get c))).toArray)

theorem table_at (c : Block q) (i : Nat) (fit : i≤(height q).get c+1) :
    (((tables q).get c)[i]?).getD 0=bottom q c*2^i := by
  rw [tables,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt]
  simpa only [pow_one] using NativeNearTables.price_read 1 _ i _ fit

theorem additions : (∑c : Block q,((height q).get c+1))=(∑x : Fin n,q.span.get x)+n*q.jump+(parts q).1 := by
  have each (c : Block q) : (height q).get c=∑x : Fin n,if block q x=c then allowance q x else 0 := by
    have h : (height q).get c=(((groups q).get c).map (allowance q)).sum := Vector.getElem_ofFn _
    rw [h,groups,BusinessIndex.bucketed_at]
    simp only [Option.some.injEq]
    have eq (xs : List (Fin n)) : ((xs.filter (fun v => decide (block q v=c))).map (allowance q)).sum=
        (xs.map (fun x => if block q x=c then allowance q x else 0)).sum := by
      induction xs with
      | nil => rfl
      | cons x xs ih => by_cases found : block q x=c <;> simp [found,ih]
    rw [eq,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [Finset.sum_add_distrib,each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [Finset.sum_comm]
  simp [allowance,Finset.sum_add_distrib]

theorem blocks_le : (parts q).1≤n := by
  let f := (parts q).2.roots.get
  have inj : Function.Injective f := by
    intro a b eq
    exact ((NativeRadialSCC.valid q.edges).root a).symm.trans ((congrArg (block q) eq).trans ((NativeRadialSCC.valid q.edges).root b))
  simpa using Fintype.card_le_of_injective f inj

variable (mirror : ∀{x y},Directed q.edges x y → Directed q.edges y x)
include mirror in
theorem same (x y : Fin n) : block q x=block q y ↔ Bottleneck.Path (Directed q.edges) x y := by
  rw [NativeRadialSCC.exact_classes]
  exact ⟨And.left,fun p => ⟨p,Kruskal.reverse_path mirror p⟩⟩

include mirror in
private theorem visits {x y : Fin n} {vs} (trace : Trace (Directed q.edges) x y vs) : x::vs⊆(groups q).get (block q x) := by
  induction trace with
  | nil => exact fun _ h => (List.mem_singleton.mp h) ▸ (member q _ _).mpr rfl
  | @cons x z y zs e _ ih =>
    intro v pin
    rcases List.mem_cons.mp pin with rfl|tail
    · exact (member q _ _).mpr rfl
    · have eq := (same q mirror x z).mpr (.cons e (.nil _))
      rw [eq]; exact ih tail

variable (step : ∀{x y},Directed q.edges x y → q.base.get y≤q.base.get x*2^allowance q x)
include step in
private theorem accumulated {x y : Fin n} {vs} (trace : Trace (Directed q.edges) x y vs) :
    q.base.get y*2^q.span.get y≤q.base.get x*2^((x::vs).map (allowance q)).sum := by
  induction trace with
  | nil x =>
    simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,Nat.add_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)) zero_le
  | @cons x z y zs e _ ih =>
    exact ih.trans ((mul_le_mul_of_nonneg_right (step e) zero_le).trans_eq (by
      simp only [List.map_cons,List.sum_cons,pow_add,mul_assoc]))

include mirror step in
theorem ceiling (x : Fin n) : q.base.get x*2^q.span.get x≤bottom q (block q x)*2^(height q).get (block q x) := by
  let c := block q x
  let u := (roots q).get c
  have origin : block q u=c := (minimum q c).1
  obtain ⟨vs,path,unique⟩ := PathBound.simple ((same q mirror u x).mp origin)
  have inGroup : u::vs⊆(groups q).get c := origin ▸ visits q (mirror:=mirror) path
  have bucketUnique : ((groups q).get c).Nodup := by rw [groups,BusinessIndex.bucketed_at]; exact (List.nodup_finRange n).filter _
  have inc : (u::vs).toFinset⊆((groups q).get c).toFinset := fun _ v => List.mem_toFinset.mpr (inGroup (List.mem_toFinset.mp v))
  have fit := Finset.sum_le_sum_of_subset (f:=allowance q) inc
  rw [List.sum_toFinset _ unique,List.sum_toFinset _ bucketUnique] at fit
  have out := accumulated q step path
  have read : (height q).get c=(((groups q).get c).map (allowance q)).sum := Vector.getElem_ofFn _
  exact out.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (fit.trans_eq read.symm)) zero_le)

end UndirectedSSSP.NativeClassSpans
