import OriginalSSSP
import DistortedRadial

/-! Original numbered parent edges, computed owner-arm geometry, and the
ordinary local hierarchy. Parallel edges are never identified. -/
namespace UndirectedSSSP.LocalArms
open OriginalSSSP (Edges)
open PathBound (Weighted)
open scoped NNReal
variable {n m : Nat}

abbrev Price (es : Edges n m) (id : Fin m) : ℝ := (es.get id).weight
abbrev Uses (es : Edges n m) (x : Fin n) (id : Fin m) (y : Fin n) :=
  OriginalOutput.Incident (OriginalSSSP.Graph es) id x (es.get id).weight y

def physical (es : Edges n m) (x : Fin n) (w : ℝ) (y : Fin n) : Prop :=
  ∃ id, Uses es x id y ∧ Price es id=w

structure Forest (es : Edges n m) where
  /-- A preorder of the actual input vertices, preserving original IDs. -/
  order : Fin n ≃ Fin n
  parent : Vector (Option (Fin n × Fin m)) n
  incidence : ∀ {x y id}, parent.get x=some (y,id) → Uses es x id y
  earlier : ∀ {x y id}, parent.get x=some (y,id) → order y < order x

structure Datum (n : Nat) where
  owner : Fin n
  steps : Nat
  length : ℝ
  radius : ℝ

def root (x : Fin n) : Datum n := ⟨x,0,0,0⟩
noncomputable def grow (price : ℝ) (d : Datum n) : Datum n :=
  ⟨d.owner,d.steps+1,price+d.length,max price d.radius⟩

/-- The working table receives exactly one update per input vertex. Each
nonroot update reads the entry of its single earlier parent. -/
noncomputable def write (es : Edges n m) (f : Forest es) (t : Vector (Datum n) n) (v : Fin n) :=
  t.set v.val (match f.parent.get v with
    | none => root v
    | some (p,id) => grow (Price es id) (t.get p)) v.isLt

noncomputable def fill (es : Edges n m) (f : Forest es) : (k : Nat) → k≤n → Vector (Datum n) n
  | 0, _ => Vector.ofFn root
  | k+1, within => write es f (fill es f k (by omega)) (f.order.symm ⟨k,within⟩)

noncomputable def data (es : Edges n m) (f : Forest es) (x : Fin n) := (fill es f n le_rfl).get x

/-- A literal path of numbered parent incidences with its exact length,
number of edges, and maximum edge weight. -/
inductive Arm {es : Edges n m} (f : Forest es) : Fin n → Datum n → Prop
  | stop {x} : f.parent.get x=none → Arm f x (root x)
  | step {x y id d} : f.parent.get x=some (y,id) → Arm f y d →
      Arm f x (grow (Price es id) d)

private theorem get_set {A : Type*} (xs : Vector A n) (i j : Fin n) (a : A) :
    (xs.set i.val a i.isLt).get j = if i=j then a else xs.get j := by
  change (xs.set i.val a i.isLt)[j.val] = _
  rw [Vector.getElem_set]
  by_cases h : i=j
  · subst j
    simp
  · have ne : i.val ≠ j.val := fun eq => h (Fin.ext eq)
    simp [h,ne]
    rfl

theorem fill_correct {es : Edges n m} (f : Forest es) (k : Nat) (within : k≤n) :
    ∀ x : Fin n, (f.order x).val<k → Arm f x ((fill es f k within).get x) := by
  induction k with
  | zero => intro _ h; omega
  | succ k old =>
    intro x done
    let j : Fin n := ⟨k,within⟩
    let v := f.order.symm j
    have index : f.order v=j := f.order.apply_symm_apply _
    by_cases eq : x=v
    · subst x
      change Arm f v ((write es f (fill es f k _) v).get v)
      unfold write
      simp only [get_set,if_pos rfl]
      cases p : f.parent.get v with
      | none => exact .stop p
      | some entry =>
        obtain ⟨y,id⟩ := entry
        have earlier := f.earlier p
        rw [index] at earlier
        exact .step p (old (by omega) y earlier)
    · change Arm f x ((write es f (fill es f k _) v).get x)
      unfold write
      simp only [get_set,Ne.symm eq,if_false]
      apply old (by omega)
      have no : (f.order x).val≠k := fun h => eq (f.order.injective ((Fin.ext h).trans index.symm))
      omega

theorem computed {es : Edges n m} (f : Forest es) (x : Fin n) : Arm f x (data es f x) :=
  fill_correct f n le_rfl x (f.order x).isLt

theorem arm_properties {es : Edges n m} {f : Forest es} {x : Fin n} {d : Datum n} (p : Arm f x d) :
    f.parent.get d.owner=none ∧ 0≤d.radius ∧ d.length≤d.steps*d.radius ∧
    Weighted (physical es) x d.owner d.length ∧ Weighted (physical es) d.owner x d.length := by
  induction p with
  | stop no => exact ⟨no,le_rfl,by simp [root],.nil _,.nil _⟩
  | @step x y id d edge _ ih =>
    obtain ⟨no,rnon,len,outward,inward⟩ := ih
    have inc := f.incidence edge
    have reverse := inc.reverse
    have inc' : physical es x (Price es id) y := ⟨id,inc,rfl⟩
    have rev' : physical es y (Price es id) x := ⟨id,reverse,rfl⟩
    have eint := Weighted.cons rev' (Weighted.nil x)
    have revpath := DistortedRadial.append inward eint
    refine ⟨no,rnon.trans (le_max_right _ _),?_,.cons inc' outward,?_⟩
    · change Price es id+d.length ≤ (↑(d.steps+1) : ℝ)*max (Price es id) d.radius
      rw [Nat.cast_add_one,add_mul,one_mul]
      have old := mul_le_mul_of_nonneg_left (le_max_right (Price es id) d.radius)
        (Nat.cast_nonneg d.steps : 0≤(d.steps:ℝ))
      linarith only [old,len,le_max_left (Price es id) d.radius]
    · simpa only [grow,add_zero,add_comm d.length] using revpath

/-- Measured maximum arm depth of the computed literal forest. -/
noncomputable def height (es : Edges n m) (f : Forest es) : Nat :=
  Finset.univ.sup (fun x => (data es f x).steps)

theorem depth_le {es : Edges n m} (f : Forest es) (x : Fin n) :
    (data es f x).steps≤height es f := Finset.le_sup (f := fun x => (data es f x).steps) (Finset.mem_univ x)

noncomputable def geometry (es : Edges n m) (f : Forest es) (large : 2≤n) :
    RadialPaths.Geometry (physical es) where
  owner := fun x => (data es f x).owner
  radius := fun x => (data es f x).radius
  armFactor := height es f
  scale := (n:ℝ)^3
  vertices := List.finRange n
  complete := FiniteMetric.member_range
  positiveFactor := Nat.cast_nonneg _
  positiveScale := by
    have hn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    exact pow_pos hn 3
  sizeBound := by
    simp only [List.length_finRange]
    have two : (2:ℝ)≤n := by exact_mod_cast large
    have square := mul_le_mul two two (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤n)
    have cube := mul_le_mul_of_nonneg_right square (by positivity : (0:ℝ)≤n)
    nlinarith only [cube]
  nonnegative := fun x => (arm_properties (computed f x)).2.1
  armOut := by
    intro x
    obtain ⟨_,rn,bound,p,_⟩ := arm_properties (computed f x)
    exact ⟨_,p,bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (depth_le f x)) rn)⟩
  armIn := by
    intro x
    obtain ⟨_,rn,bound,_,p⟩ := arm_properties (computed f x)
    exact ⟨_,p,bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (depth_le f x)) rn)⟩

end UndirectedSSSP.LocalArms
