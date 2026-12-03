import LocalWords

/-! The root bottleneck condition used by local word compilation follows
from an augmented Kruskal tree of the actual numbered input. The same proof
charges both endpoints of every edge between different owners. -/
namespace UndirectedSSSP.RootCertificate
open LocalArms LocalAdmission
open OriginalSSSP (Edges)
open Bottleneck (Below Path)
open scoped NNReal
noncomputable section
variable {n m : Nat}

theorem arm_unique {es : Edges n m} {f : Forest es} {x : Fin n} {d e : Datum n}
    (p : Arm f x d) (q : Arm f x e) : d=e := by
  induction p generalizing e with
  | stop none =>
    cases q with
    | stop => rfl
    | step yes _ => rw [none] at yes; contradiction
  | step yes _ ih =>
    cases q with
    | stop none => rw [none] at yes; contradiction
    | step other source =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (yes.symm.trans other))
      rw [ih source]

theorem root_value {es : Edges n m} {f : Forest es} {x : Fin n} (rooted : f.parent.get x=none) :
    data es f x=root x := arm_unique (computed f x) (Arm.stop rooted)

theorem parent_value {es : Edges n m} {f : Forest es} {x y : Fin n} {id : Fin m}
    (step : f.parent.get x=some (y,id)) : data es f x=grow (Price es id) (data es f y) :=
  arm_unique (computed f x) (Arm.step step (computed f y))

/-- Check the original graph envelope in both directions. This is one
arithmetic test per numbered row, independent of shadow or shell data. -/
def balanced (es : Edges n m) (f : Forest es) (id : Fin m) : Prop :=
  let x := (es.get id).left
  let y := (es.get id).right
  (data es f x).radius=(data es f y).radius ∨
    max (data es f x).radius (data es f y).radius≤Price es id

instance (es : Edges n m) (f : Forest es) (id : Fin m) : Decidable (balanced es f id) :=
  inferInstanceAs (Decidable (_ ∨ _))

def check (es : Edges n m) (f : Forest es) := (List.finRange m).all (fun id => decide (balanced es f id))

theorem minimal_of_edges {es : Edges n m} {f : Forest es}
    (law : ∀ {x y id}, Uses es x id y → (data es f x).radius≤max (Price es id) (data es f y).radius) :
    RootMinimal es f := by
  intro x q a rootQ apos walk
  have route : ∀ {u v}, Path (Below (physical es) a) u v → (data es f v).radius≤a → (data es f u).radius≤a := by
    intro u v p
    induction p with
    | nil => exact id
    | cons step _ ih =>
      rintro atEnd
      obtain ⟨_,⟨id,inc,rfl⟩,cheap⟩ := step
      exact (law inc).trans (max_le cheap (ih atEnd))
  apply route walk
  rw [root_value rootQ]
  exact apos

theorem check_exact (es : Edges n m) (f : Forest es) : check es f=true ↔ RootMinimal es f := by
  constructor
  · intro passed
    apply minimal_of_edges
    intro x y id inc
    have cheap : balanced es f id := of_decide_eq_true ((List.all_eq_true.mp passed) id (FiniteMetric.member_range _))
    obtain ⟨e,look,_,ends⟩ := inc
    have eq : es.get id=e := Option.some.inj look
    subst e
    unfold balanced at cheap
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b] at cheap
      rcases cheap with same | low
      · rw [same]; exact le_max_right _ _
      · exact ((le_max_left _ _).trans low).trans (le_max_left _ _)
    · rw [a,b] at cheap
      rcases cheap with same | low
      · rw [same]; exact le_max_right _ _
      · exact ((le_max_right _ _).trans low).trans (le_max_left _ _)
  · intro minimal
    apply List.all_eq_true.mpr
    intro id _
    apply decide_eq_true
    have inc : Uses es (es.get id).left id (es.get id).right := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    have l := edge_level minimal inc
    have r := edge_level minimal inc.reverse
    unfold balanced
    by_cases yes : (data es f (es.get id).left).radius = (data es f (es.get id).right).radius
    · exact .inl yes
    · apply Or.inr
      apply max_le
      · rcases le_max_iff.mp l with cheap | smaller
        · exact cheap
        · rcases le_max_iff.mp r with cheap | larger
          · exact smaller.trans cheap
          · exact (yes (le_antisymm smaller larger)).elim
      · rcases le_max_iff.mp r with cheap | smaller
        · exact cheap
        · rcases le_max_iff.mp l with cheap | larger
          · exact smaller.trans cheap
          · exact (yes (le_antisymm larger smaller)).elim

abbrev Aug (n : Nat) := Kruskal.Edge (Option (Fin n)) ℝ≥0

def original (es : Edges n m) (id : Fin m) : Aug n :=
  ⟨some (es.get id).left,(es.get id).weight,some (es.get id).right⟩

def augmented (es : Edges n m) (f : Forest es) : List (Aug n) :=
  ((List.finRange n).filter (fun x => (f.parent.get x).isNone)).map (fun x => ⟨none,0,some x⟩) ++
    (List.finRange m).map (original es)

def up (es : Edges n m) (f : Forest es) (x y : Fin n) (w : ℝ≥0) : Prop :=
  match f.parent.get x with
  | none => False
  | some (p,id) => p=y ∧ (es.get id).weight=w

def tree (es : Edges n m) (f : Forest es) : Option (Fin n) → ℝ≥0 → Option (Fin n) → Prop
  | none, _, none => False
  | some x, w, none | none, w, some x => f.parent.get x=none ∧ w=0
  | some x,w,some y => up es f x y w ∨ up es f y x w

instance (es : Edges n m) (f : Forest es) (x y : Fin n) (w : ℝ≥0) : Decidable (up es f x y w) := by
  unfold up
  split <;> infer_instance

instance (es : Edges n m) (f : Forest es) (x y : Option (Fin n)) (w : ℝ≥0) :
    Decidable (tree es f x w y) := by cases x <;> cases y <;> unfold tree <;> infer_instance

theorem symmetric {es : Edges n m} {f : Forest es} {x y : Option (Fin n)} {w : ℝ≥0}
    (h : tree es f x w y) : tree es f y w x := by
  cases x <;> cases y <;> first | exact h | exact h.symm

/-- The verifier reads only the actual accepted Kruskal records and the
caller’s original numbered parent vector. Its premise identifies the
standard spanning forest in a graph with zero links to the owner pivots. -/
def verify (es : Edges n m) (f : Forest es) :=
  (Kruskal.forest (augmented es f)).all (fun e => decide (tree es f e.x e.cost e.y))

theorem retained {es : Edges n m} {f : Forest es} (verified : verify es f=true)
    {a b : Option (Fin n)} {w : ℝ≥0} (e : Kruskal.edges (Kruskal.forest (augmented es f)) a w b) :
    tree es f a w b := by
  obtain ⟨q,inside,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := e
  · exact of_decide_eq_true (List.all_eq_true.mp verified _ inside)
  · exact symmetric (of_decide_eq_true (List.all_eq_true.mp verified _ inside))

theorem replacement {es : Edges n m} {f : Forest es} (verified : verify es f=true)
    {x y id} (e : Uses es x id y) : Path (Below (tree es f) (es.get id).weight) (some x) (some y) := by
  have mem : original es id∈augmented es f :=
    List.mem_append_right _ (List.mem_map.mpr ⟨id,FiniteMetric.member_range _,rfl⟩)
  obtain ⟨q,look,_,dir⟩ := e
  have eq : es.get id=q := Option.some.inj look
  subst q
  have path : Path (Below (tree es f) (es.get id).weight)
      (some (es.get id).left) (some (es.get id).right) :=
    (Kruskal.path_for_edge (augmented es f) mem).mono
      (fun ⟨w,h,b⟩ => ⟨w,retained verified h,b⟩)
  rcases dir with ⟨a,b⟩ | ⟨a,b⟩
  · simpa only [a,b] using path
  · exact Kruskal.reverse_path (fun ⟨u,h,hu⟩ => ⟨u,symmetric h,hu⟩) (by simpa only [a,b] using path)

theorem up_values {es : Edges n m} {f : Forest es} {x y : Fin n} {w : ℝ≥0} (h : up es f x y w) :
    (data es f x).owner=(data es f y).owner ∧ (data es f x).radius=max (w:ℝ) (data es f y).radius := by
  unfold up at h
  cases parent : f.parent.get x with
  | none => simp [parent] at h
  | some entry =>
    obtain ⟨p,id⟩ := entry
    simp only [parent] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [parent_value parent]
    exact ⟨rfl,rfl⟩

theorem cheap_tree {es : Edges n m} {f : Forest es} {x y : Fin n} {w : ℝ≥0}
    (e : tree es f (some x) w (some y)) (cheap : (w:ℝ)<(data es f x).radius) :
    (data es f y).owner=(data es f x).owner ∧ (data es f y).radius=(data es f x).radius := by
  rcases e with upXY | upYX
  · obtain ⟨own,r⟩ := up_values upXY
    have h := (le_max_iff.mp r.le).resolve_left (not_le_of_gt cheap)
    exact ⟨own.symm,le_antisymm ((le_max_right _ _).trans r.ge) h⟩
  · obtain ⟨own,r⟩ := up_values upYX
    exact ⟨own,r.trans (max_eq_right cheap.le)⟩

def zone (es : Edges n m) (f : Forest es) (x : Fin n) (q : Option (Fin n)) : Prop :=
  ∃ v, q=some v ∧ (data es f v).owner=(data es f x).owner ∧ (data es f v).radius=(data es f x).radius

theorem keep_zone {es : Edges n m} {f : Forest es} (x : Fin n) {a : ℝ≥0} (cheap : (a:ℝ)<(data es f x).radius)
    {u v : Option (Fin n)} (inside : zone es f x u) (e : Below (tree es f) a u v) : zone es f x v := by
  obtain ⟨z,rfl,own,r⟩ := inside
  obtain ⟨w,edge,le⟩ := e
  have bound : (w:ℝ)<(data es f z).radius := by rw [r]; exact lt_of_le_of_lt (by exact_mod_cast le) cheap
  cases v with
  | none =>
    have rootZ := edge.1
    rw [root_value rootZ] at bound
    exact False.elim (not_lt_of_ge w.property bound)
  | some t =>
    obtain ⟨own',r'⟩ := cheap_tree edge bound
    exact ⟨t,rfl,own'.trans own,r'.trans r⟩

/-- In particular two owners can never meet through an original edge strictly
cheaper than either endpoint radius, including equal-price plateaus. -/
theorem cheap_original {es : Edges n m} {f : Forest es} (verified : verify es f=true) {x y id}
    (e : Uses es x id y) (cheap : Price es id<(data es f x).radius) :
    (data es f y).owner=(data es f x).owner ∧ (data es f y).radius=(data es f x).radius := by
  have along : ∀ {a b}, Path (Below (tree es f) (es.get id).weight) a b → zone es f x a → zone es f x b := by
    intro a b path
    induction path with
    | nil => exact fun h => h
    | cons ec _ ih => exact fun h => ih (keep_zone x cheap h ec)
  obtain ⟨z,same,own,r⟩ := along (replacement verified e) ⟨x,rfl,rfl,rfl⟩
  cases Option.some.inj same
  exact ⟨own,r⟩

theorem crossing {es : Edges n m} {f : Forest es} (verified : verify es f=true) {x y id}
    (e : Uses es x id y) (different : (data es f x).owner≠(data es f y).owner) :
    max (data es f x).radius (data es f y).radius≤Price es id := by
  apply max_le
  · by_contra! below
    exact different (cheap_original verified e below).1.symm
  · by_contra! below
    exact different (cheap_original verified e.reverse below).1

theorem minimal {es : Edges n m} {f : Forest es} (verified : verify es f=true) : RootMinimal es f := by
  apply minimal_of_edges
  intro x y id e
  by_cases below : Price es id<(data es f x).radius
  · have level := (cheap_original verified e below).2
    rw [←level]; exact le_max_right _ _
  · exact (le_of_not_gt below).trans (le_max_left _ _)

end
end UndirectedSSSP.RootCertificate
