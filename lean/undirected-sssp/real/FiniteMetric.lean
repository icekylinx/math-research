import RealWeights
import SSSP.SingleSource
import PathBound

/-! A total reference metric on arbitrary finite nonnegative real graphs.
All distances are computed from the supplied adjacency lists; the labels also
provide concrete witnesses for the geometry and the output certificates. -/
namespace UndirectedSSSP.FiniteMetric
open scoped NNReal
open UndirectedSSSP.SingleSource
open UndirectedSSSP.Hardening (Walk)
open UndirectedSSSP.Bottleneck (Path)
open UndirectedSSSP.PathBound (Trace simple)
variable {n : Nat}
abbrev Graph (n : Nat) := Fin n → List (Fin n × ℝ≥0)

def maxOf {D : Type*} [LinearOrder D] (base : D) (xs : List D) : D := xs.foldr max base

theorem item_le {D : Type*} [LinearOrder D] (base : D) {xs : List D} {u : D}
    (hu : u ∈ xs) : u ≤ maxOf base xs := by
  induction xs with
  | nil => cases hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

noncomputable def maxWeight (g : Graph n) : ℝ≥0 :=
  maxOf 0 ((List.finRange n).flatMap (fun v => (g v).map Prod.snd))

theorem member_range (v : Fin n) : v ∈ List.finRange n := by
  exact List.mem_of_getElem (i := v.val) (h := by simp) (by apply Fin.ext; simp)

theorem weight_le {g : Graph n} {x y : Fin n} {w : ℝ≥0} (e : edge g x w y) :
    w ≤ maxWeight g := by
  apply item_le
  exact List.mem_flatMap.mpr ⟨x,member_range x,List.mem_map.mpr ⟨(y,w),e,rfl⟩⟩

theorem join_walk {g : Graph n} {x y z : Fin n} {p q : ℝ≥0}
    (a : Walk (edge g) x y p) (b : Walk (edge g) y z q) : Walk (edge g) x z (p+q) := by
  induction b with
  | nil => simpa using a
  | snoc _ e ih => simpa only [←add_assoc] using Walk.snoc ih e

theorem forget {g : Graph n} {x y : Fin n} {p : ℝ≥0} (a : Walk (edge g) x y p) :
    Path (fun i j => ∃ w, edge g i w j) x y := by
  induction a with
  | nil => exact .nil _
  | snoc _ e ih => exact ih.append (.cons ⟨_,e⟩ (.nil _))

theorem trace_cost {g : Graph n} {x y : Fin n} {xs : List (Fin n)}
    (t : Trace (fun i j => ∃ w, edge g i w j) x y xs) :
    ∃ cost, Walk (edge g) x y cost ∧ cost ≤ xs.length * maxWeight g := by
  induction t with
  | nil x => exact ⟨0,.nil,by simp⟩
  | @cons x z y xs step _ ih =>
    obtain ⟨w,edge⟩ := step
    obtain ⟨q,tail,bound⟩ := ih
    have first : Walk (SingleSource.edge g) x z w := by
      simpa only [zero_add] using Walk.snoc (Walk.nil (s := x)) edge
    refine ⟨w+q,join_walk first tail,?_⟩
    simp only [List.length_cons,Nat.cast_add_one,add_mul,one_mul]
    simpa only [add_comm] using add_le_add (weight_le edge) bound

noncomputable def cap (g : Graph n) : ℝ≥0 := n*maxWeight g

theorem exists_short {g : Graph n} {s v : Fin n} {p : ℝ≥0} (w : Walk (edge g) s v p) :
    ∃ q, Walk (edge g) s v q ∧ q ≤ cap g := by
  obtain ⟨xs,h,nodup⟩ := simple (forget w)
  obtain ⟨q,route,price⟩ := trace_cost h
  have sub : s::xs ⊆ List.finRange n := fun ⦃u⦄ _ => member_range u
  have bound := (List.subperm_of_subset nodup sub).length_le
  simp only [List.length_cons,List.length_finRange] at bound
  have card : (xs.length : ℝ≥0) ≤ n := Nat.cast_le.mpr (by omega)
  exact ⟨q,route,price.trans (mul_le_mul_of_nonneg_right card zero_le)⟩

/-- A single threshold search shares one state across the entire returned
vector. The extra unit is a finite sentinel strictly above every simple route. -/
noncomputable def distances (g : Graph n) (s : Fin n) : Fin n → Option ℝ≥0 :=
  let bound := cap g
  let out := ThresholdCalendar.solveAtom g (seed s (bound+1)) bound true
  fun v => if out.label v ≤ bound then some (out.label v) else none

theorem finite_exact (g : Graph n) (s v : Fin n) {p : ℝ≥0}
    (result : distances g s v = some p) :
    Walk (edge g) s v p ∧ ∀ q, Walk (edge g) s v q → p ≤ q := by
  have above : ¬cap g+1 ≤ cap g := not_le_of_gt (lt_add_one _)
  have exact := query_spec g s v _ _ above p result
  exact ⟨exact.1,exact.2.2⟩

theorem infinity_iff (g : Graph n) (s v : Fin n) :
    distances g s v = none ↔ ¬∃ q, Walk (edge g) s v q := by
  constructor
  · intro empty ⟨p,path⟩
    obtain ⟨q,short,bound⟩ := exists_short path
    obtain ⟨k,found⟩ := query_exists g s v _ (cap g+1) short bound
    have impossible : (none : Option ℝ≥0) = some k := empty.symm.trans found
    cases impossible
  · intro unreachable
    cases eq : distances g s v with
    | none => rfl
    | some p => exact (unreachable ⟨p,(finite_exact g s v eq).1⟩).elim

end UndirectedSSSP.FiniteMetric
