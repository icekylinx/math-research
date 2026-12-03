import FiniteMetric
import Bottleneck
import Mathlib.Data.List.FinRange

/-! One topological sweep computes the least incoming seed on a finite DAG.
Each incidence compares two registers and updates one integer-indexed slot.
Reversing the DAG computes outgoing seeds by the identical algorithm. -/
namespace UndirectedSSSP.GateSweep
variable {n : Nat} {D : Type*} [LinearOrder D]
abbrev V (n : Nat) := Fin n
abbrev Table (D : Type*) (n : Nat) := Vector D n
abbrev Rows (n : Nat) := V n → List (V n)

def write (a : Table D n) (y : V n) (d : D) := a.set y.val (min d (a.get y)) y.isLt

theorem read_write (a : Table D n) (y z : V n) (d : D) :
    (write a y d).get z=if y=z then min d (a.get y) else a.get z := by
  change (a.set y.val (min d a[y.val]) y.isLt)[z.val] =
    if y = z then min d a[y.val] else a[z.val]
  simp only [Vector.getElem_set, Fin.val_inj]

def scatter (d : D) (a : Table D n) : List (V n) → Table D n
  | [] => a
  | y::ys => scatter d (write a y d) ys

theorem scatter_spec (a : Table D n) (d : D) (ys : List (V n)) (z : V n) :
    (scatter d a ys).get z=if z∈ys then min d (a.get z) else a.get z := by
  induction ys generalizing a with
  | nil => simp [scatter]
  | cons y ys ih =>
    rw [scatter,ih,read_write]
    by_cases eq : y=z
    · subst y
      by_cases h : z∈ys <;> simp [h]
    · by_cases h : z∈ys <;> simp [eq,Ne.symm eq,h]

def run (adj : Rows n) (a : Table D n) : List (V n) → Table D n
  | [] => a
  | x::xs => run adj (scatter (a.get x) a (adj x)) xs

theorem decreases (adj : Rows n) (a : Table D n) (xs : List (V n)) (z : V n) :
    (run adj a xs).get z≤a.get z := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    apply (ih (scatter (a.get x) a (adj x))).trans
    rw [scatter_spec]
    split
    · exact min_le_right _ _
    · rfl

theorem untouched (adj : Rows n) (a : Table D n) (xs : List (V n)) (z : V n)
    (no : ∀ y∈xs,z∉adj y) : (run adj a xs).get z=a.get z := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [run,ih _ (fun y hy => no _ (List.mem_cons_of_mem _ hy)),scatter_spec,if_neg (no x List.mem_cons_self)]

theorem run_append (adj : Rows n) (a : Table D n) (pre post : List (V n)) :
    run adj a (pre++post)=run adj (run adj a pre) post := by
  induction pre generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _

def reaches (adj : Rows n) := Bottleneck.Path (fun x y => y∈adj x)

theorem attained (adj : Rows n) (seed : Table D n) (xs : List (V n)) (z : V n) :
    ∃ u, reaches adj u z ∧ (run adj seed xs).get z=seed.get u := by
  have inv (ys : List (V n)) (a : Table D n)
      (old : ∀ v, ∃ u,reaches adj u v ∧ a.get v=seed.get u) :
      ∀ v, ∃ u,reaches adj u v ∧ (run adj a ys).get v=seed.get u := by
    induction ys generalizing a with
    | nil => exact old
    | cons x ys ih =>
      apply ih
      intro v
      rw [scatter_spec]
      by_cases hit : v∈adj x
      · rw [if_pos hit]
        by_cases less : a.get x≤a.get v
        · obtain ⟨u,p,h⟩ := old x
          exact ⟨u,p.append (.cons hit (.nil _)),(min_eq_left less).trans h⟩
        · simpa only [min_eq_right (le_of_not_ge less)] using old v
      · simpa only [if_neg hit] using old v
  exact inv xs seed (fun v => ⟨v,.nil _,rfl⟩) z

theorem suffix_larger {xs : List (V n)} (nd : xs.Pairwise (·<·))
    {x : V n} {pre post : List (V n)} (eq : xs=pre++x::post) : ∀z∈post,x<z := by
  subst xs
  exact (List.pairwise_cons.mp (List.pairwise_append.mp nd).2.1).1

def forward (adj : Rows n) (seed : Table D n) := run adj seed (List.finRange n)

theorem arc_min (adj : Rows n) (seed : Table D n) (sorted : ∀ x, ∀ y∈adj x,x<y)
    {x y : V n} (arc : y∈adj x) : (forward adj seed).get y≤(forward adj seed).get x := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem (FiniteMetric.member_range x)
  let a := run adj seed pre
  have ordered : (List.finRange n).Pairwise (·<·) := List.pairwise_lt_finRange _
  have suf := suffix_larger ordered eq
  have stationary : (run adj a (x::post)).get x=a.get x := untouched _ _ _ _ (by
    intro z hz edge
    rcases List.mem_cons.mp hz with rfl | h
    · exact lt_irrefl _ (sorted _ _ edge)
    · exact (not_lt_of_ge (suf _ h).le) (sorted _ _ edge))
  unfold forward
  rw [eq,run_append]
  change (run adj a (x::post)).get y≤(run adj a (x::post)).get x
  rw [stationary,run]
  apply (decreases _ _ _ _).trans
  rw [scatter_spec,if_pos arc]
  exact min_le_left _ _

theorem least (adj : Rows n) (seed : Table D n) (sorted : ∀ x,∀ y∈adj x,x<y)
    {u z : V n} (p : reaches adj u z) : (forward adj seed).get z≤seed.get u := by
  have descend {i j : V n} (r : reaches adj i j) :
      (forward adj seed).get j≤(forward adj seed).get i := by
    induction r with
    | nil => rfl
    | cons e _ ih => exact ih.trans (arc_min _ _ sorted e)
  exact (descend p).trans (decreases _ _ _ _)

def comparisons (adj : Rows n) : List (V n) → Nat
  | [] => 0
  | x::xs => (adj x).length + comparisons adj xs

theorem exact_comparisons (adj : Rows n) (xs : List (V n)) :
    comparisons adj xs=(xs.map (fun x => (adj x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg ((adj x).length+·) ih

end UndirectedSSSP.GateSweep
