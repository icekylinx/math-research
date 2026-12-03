import OriginalSSSP
import PaddedBalls
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite, deterministic annulus step on the residual original graph.
Each ball is defined using a computed shortest-distance vector. The selected
radius has simultaneous diameter, progress and weighted boundary guarantees. -/
namespace UndirectedSSSP.MetricBalls
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open Hardening (Walk)
variable {n m : Nat}
abbrev Sites (n : Nat) := Finset (Fin n)

def induced (es : Edges n m) (r : Sites n) : FiniteMetric.Graph n := fun x =>
  if x∈r then (OriginalSSSP.adj es x).filter (fun z => decide (z.1∈r)) else []

theorem induced_iff (es : Edges n m) (r : Sites n) (x y : Fin n) (w : ℝ≥0) :
    SingleSource.edge (induced es r) x w y ↔
      x∈r ∧ y∈r ∧ SingleSource.edge (OriginalSSSP.adj es) x w y := by
  by_cases inside : x∈r <;> simp [SingleSource.edge,induced,inside,and_comm]

theorem symm {es : Edges n m} {r : Sites n} {x y : Fin n} {w : ℝ≥0}
    (e : SingleSource.edge (induced es r) x w y) : SingleSource.edge (induced es r) y w x := by
  obtain ⟨hx,hy,h⟩ := (induced_iff _ _ _ _ _).mp e
  obtain ⟨i,inc⟩ := (OriginalSSSP.adj_iff _ _ _ _).mp h
  exact (induced_iff _ _ _ _ _).mpr ⟨hy,hx,(OriginalSSSP.adj_iff _ _ _ _).mpr ⟨i,inc.reverse⟩⟩

theorem reverse {es : Edges n m} {r : Sites n} {x y : Fin n} {w : ℝ≥0}
    (p : Walk (SingleSource.edge (induced es r)) x y w) :
    Walk (SingleSource.edge (induced es r)) y x w := by
  induction p with
  | nil => exact .nil
  | snoc _ e ih =>
    have one := Walk.snoc (Walk.nil (edge := SingleSource.edge (induced es r))) (symm e)
    simpa only [zero_add,add_zero,add_comm] using FiniteMetric.join_walk one ih

noncomputable def ball (es : Edges n m) (r : Sites n) (c : Fin n) (a : ℝ≥0) : Sites n :=
  let dist := FiniteMetric.distances (induced es r) c
  r.filter (fun v => (match dist v with | some d => decide (d≤a) | none => false) = true)

theorem ball_iff {es : Edges n m} {r : Sites n} {c v : Fin n} {a : ℝ≥0} :
    v∈ball es r c a ↔ v∈r ∧ ∃ w, Walk (SingleSource.edge (induced es r)) c v w ∧ w≤a := by
  unfold ball
  simp only [mem_filter]
  cases h : FiniteMetric.distances (induced es r) c v with
  | none =>
    constructor
    · rintro ⟨_,imp⟩; contradiction
    · rintro ⟨_,w,p,_⟩; exact ((FiniteMetric.infinity_iff _ _ _).mp h ⟨_,p⟩).elim
  | some d =>
    obtain ⟨p,least⟩ := FiniteMetric.finite_exact _ _ _ h
    simpa only [decide_eq_true_eq] using (show (_ ∧ d≤a) ↔ _ from
      ⟨fun ⟨v,h⟩ => ⟨v,d,p,h⟩,fun ⟨v,w,walk,b⟩ => ⟨v,(least w walk).trans b⟩⟩)

theorem ball_mono {es : Edges n m} {r : Sites n} {c : Fin n} {a b : ℝ≥0} (le : a≤b) :
    ball es r c a ⊆ ball es r c b := by
  intro v h
  obtain ⟨hv,w,p,b⟩ := ball_iff.mp h
  exact ball_iff.mpr ⟨hv,w,p,b.trans le⟩

theorem diameter {es : Edges n m} {r : Sites n} {c x y : Fin n} {a : ℝ≥0}
    (hx : x∈ball es r c a) (hy : y∈ball es r c a) :
    ∃ w, Walk (SingleSource.edge (induced es r)) x y w ∧ w≤2*a := by
  obtain ⟨_,p,px,lp⟩ := ball_iff.mp hx
  obtain ⟨_,q,py,lq⟩ := ball_iff.mp hy
  exact ⟨p+q,FiniteMetric.join_walk (reverse px) py,by simpa only [two_mul] using add_le_add lp lq⟩

def mass (w : Fin n → Nat) (r : Sites n) := r.sum w

theorem mass_mono (w : Fin n → Nat) {x y : Sites n} (sub : x⊆y) : mass w x ≤ mass w y :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

def scale (d : ℝ≥0) (i : Nat) := (i:ℝ≥0)*d

theorem scale_mono (d : ℝ≥0) {i j : Nat} (ij : i≤j) : scale d i ≤ scale d j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ij) zero_le

structure Piece (n : Nat) where
  center : Fin n
  index : Nat
  inner : Sites n
  middle : Sites n
  outer : Sites n

noncomputable def index (es : Edges n m) (r : Sites n) (c : Fin n) (d : ℝ≥0)
    (w : Fin n → Nat) (q : Nat) : Nat :=
  let f := fun i => mass w (ball es r c (scale d (2*i)))
  ((List.range (q*((mass w r).log2+1))).find? (fun i => decide (q*(f (i+1)-f i)≤f i))).getD 0

noncomputable def piece (es : Edges n m) (r : Sites n) (nonempty : r.Nonempty) (d : ℝ≥0)
    (w : Fin n → Nat) (q : Nat) : Piece n :=
  let c := r.min' nonempty
  let i := index es r c d w q
  ⟨c,i,ball es r c (scale d (2*i)),ball es r c (scale d (2*i+1)),ball es r c (scale d (2*(i+1)))⟩

theorem index_spec (es : Edges n m) (r : Sites n) (c : Fin n) (hc : c∈r) (d : ℝ≥0)
    (w : Fin n → Nat) (positive : 0<w c) (q : Nat) (hq : 0<q) :
    let i := index es r c d w q
    let f := fun j => mass w (ball es r c (scale d (2*j)))
    i<q*((mass w r).log2+1) ∧ q*(f (i+1)-f i)≤f i := by
  let f := fun i => mass w (ball es r c (scale d (2*i)))
  have mono : Monotone f := fun a b h => mass_mono w (ball_mono (scale_mono d (by omega)))
  have atZero : c∈ball es r c (scale d (2*0)) := ball_iff.mpr ⟨hc,0,.nil,zero_le⟩
  have initial : 0<f 0 := positive.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) atZero)
  have max (i : Nat) : f i≤mass w r := mass_mono w (fun _ h => (ball_iff.mp h).1)
  obtain ⟨j,small,good⟩ := PaddedBalls.thin_annulus f mono hq initial max
  let limit := q*((mass w r).log2+1)
  let test := fun j => decide (q*(f (j+1)-f j)≤f j)
  have found : ∃ i, (List.range limit).find? test=some i := by
    cases eq : (List.range limit).find? test with
    | none =>
      exact (List.find?_eq_none.mp eq j (List.mem_range.mpr small) (decide_eq_true good)).elim
    | some i => exact ⟨i,rfl⟩
  obtain ⟨i,hi⟩ := found
  have id : index es r c d w q=i := by change ((List.range limit).find? test).getD 0=i; rw [hi];rfl
  exact id ▸ ⟨List.mem_range.mp (List.mem_of_find?_eq_some hi),
    of_decide_eq_true (List.find?_some (p := test) hi)⟩


theorem nested (es : Edges n m) (r : Sites n) (ne : r.Nonempty) (d : ℝ≥0)
    (w : Fin n → Nat) (q : Nat) :
    let p := piece es r ne d w q
    p.inner.Nonempty ∧ p.inner⊆p.middle ∧ p.middle⊆p.outer ∧ p.outer⊆r := by
  let c := r.min' ne
  let i := index es r c d w q
  refine ⟨⟨c,ball_iff.mpr ⟨r.min'_mem ne,0,.nil,zero_le⟩⟩,
    ball_mono (scale_mono d (show 2*i≤2*i+1 by omega)),
    ball_mono (scale_mono d (show 2*i+1≤2*(i+1) by omega)),?_⟩
  exact fun _ h => (ball_iff.mp h).1

theorem mass_split (w : Fin n → Nat) {s r : Sites n} (sr : s⊆r) :
    mass w (r\s)+mass w s=mass w r := Finset.sum_sdiff sr

theorem local_charge (es : Edges n m) (r : Sites n) (ne : r.Nonempty) (d : ℝ≥0)
    (w : Fin n → Nat) (wp : ∀ x, 0<w x) (q : Nat) (pos : 0<q) :
    let p := piece es r ne d w q
    q*mass w (p.outer\p.inner) ≤ mass w p.middle := by
  let p := piece es r ne d w q
  have ⟨_,im,mo,_⟩ := nested es r ne d w q
  have split : mass w (p.outer\p.inner)+mass w p.inner=mass w p.outer := mass_split w (im.trans mo)
  have exact := (index_spec es r _ (r.min'_mem ne) d w (wp _) q pos).2
  change q*(mass w p.outer-mass w p.inner) ≤ mass w p.inner at exact
  have eq : mass w p.outer-mass w p.inner=mass w (p.outer\p.inner) := by omega
  exact (eq ▸ exact).trans (mass_mono w im)

noncomputable def partition (es : Edges n m) (d : ℝ≥0) (w : Fin n → Nat) (q : Nat)
    (r : Sites n) : List (Piece n) :=
  if ne : r.Nonempty then
    let p := piece es r ne d w q
    p :: partition es d w q (r\p.middle)
  else []
termination_by r.card
decreasing_by
  obtain ⟨inner,im,mo,sub⟩ := nested es r ne d w q
  exact card_lt_card (sdiff_ssubset (mo.trans sub) (inner.mono im))

def boundary (w : Fin n → Nat) (ps : List (Piece n)) :=
  (ps.map (fun p => mass w (p.outer\p.inner))).sum

theorem total_charge (es : Edges n m) (d : ℝ≥0) (w : Fin n → Nat)
    (wp : ∀ v, 0<w v) (q : Nat) (qp : 0<q) (r : Sites n) :
    q*boundary w (partition es d w q r) ≤ mass w r := by
  induction r using partition.induct es d w q with
  | case1 r ne p ih =>
    obtain ⟨_,_,mo,sub⟩ := nested es r ne d w q
    have split : mass w (r\p.middle)+mass w p.middle=mass w r := mass_split w (mo.trans sub)
    have charge : q*mass w (p.outer\p.inner) ≤ mass w p.middle := local_charge es r ne d w wp q qp
    rw [partition,dif_pos ne]
    change q*(mass w (p.outer\p.inner)+boundary w (partition es d w q (r\p.middle))) ≤ _
    rw [Nat.mul_add]
    omega
  | case2 r empty =>
    rw [partition,dif_neg empty]
    simp [boundary]

theorem partition_sites (es : Edges n m) (d : ℝ≥0) (w : Fin n → Nat)
    (q : Nat) (r : Sites n) (v : Fin n) :
    (∃ p ∈ partition es d w q r, v∈p.middle) ↔ v∈r := by
  induction r using partition.induct es d w q with
  | case1 r ne p ih =>
    obtain ⟨_,_,mo,sub⟩ := nested es r ne d w q
    rw [partition,dif_pos ne]
    constructor
    · rintro ⟨part,hp,here⟩
      obtain rfl | later := List.mem_cons.mp hp
      · exact (mo.trans sub) here
      · exact (mem_sdiff.mp (ih.mp ⟨part,later,here⟩)).1
    · intro hv
      by_cases hp : v∈p.middle
      · exact ⟨p,List.mem_cons_self,hp⟩
      · obtain ⟨part,later,here⟩ := ih.mpr (mem_sdiff.mpr ⟨hv,hp⟩)
        exact ⟨part,List.mem_cons_of_mem _ later,here⟩
  | case2 r empty =>
    rw [partition,dif_neg empty]
    simp [Finset.not_nonempty_iff_eq_empty.mp empty]

end UndirectedSSSP.MetricBalls
