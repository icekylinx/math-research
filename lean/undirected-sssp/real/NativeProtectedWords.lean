import NativeShortestDependencies
import NativeDelays
import SSSP.Geometry

/-! Natural support of contiguous words of original tight edges and actual
host hooks. Body runs have their verified occupied size, and each later
run is charged to the boundary step that enters it. -/

noncomputable section

namespace UndirectedSSSP.NativeProtectedWords

open scoped NNReal
open OriginalOutput (Incident OriginalWalk IsDistance)
open NativeShortestDependencies (height radius)
open NativeSelectedPaths (graph)
open UndirectedSSSP.Geometry (multiple double SoftRun JoinedRuns)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)
variable (dist : Fin n → ℝ≥0)

inductive Step : Fin n → Fin n → ℝ≥0 → ℝ≥0 → Prop
  | internal {x y i w j}
      (edge : Incident (graph es) i x w y) (pos : 0<w) (tight : dist x+w=dist y)
      (tail : g.owner.get x=some j) (head : g.owner.get y=some j) :
      Step x y w (w+radius g x+radius g y)
  | external {x y i w}
      (edge : Incident (graph es) i x w y) (pos : 0<w) (tight : dist x+w=dist y)
      (tail : radius g x ≤ double w) (head : radius g y ≤ double w) :
      Step x y w (w+radius g x+radius g y)
  | hook {y}
      (pos : 0<radius g y)
      (low : Protected.triple (dist ((NativeRoles.table g).get y).host) ≤
        Protected.triple (dist y)+radius g y) :
      Step ((NativeRoles.table g).get y).host y (radius g y) (double (radius g y))

theorem Step.protected {x y : Fin n} {w c : ℝ≥0} (step : Step g dist x y w c) :
    Protected.Step dist (radius g) x w y := by
  cases step with
  | internal edge _ tight _ _ | external edge _ tight _ _ =>
    exact .tight _ _ _ tight.symm (NativeShortestDependencies.radius_le_of_edge g edge)
  | @hook y _ low =>
    let h := ((NativeRoles.table g).get y).host
    have marked := (NativeRoles.host_sound g y).1
    have hard : ((NativeRoles.table g).get h).hard=true := by
      rw [NativeRoles.table_read]
      exact marked
    have zero := NativeDelays.hard_radius_zero g h hard
    rw [NativeRoles.table_read] at zero
    exact .hook h y _ zero rfl low

theorem Step.positive {x y : Fin n} {w c : ℝ≥0} (step : Step g dist x y w c) : 0<w := by
  cases step <;> assumption

inductive Word : Fin n → Fin n → ℝ≥0 → ℝ≥0 → Prop
  | nil (x) : Word x x 0 0
  | cons : Step g dist x y w c → Word y z v d → Word x z (w+v) (c+d)

theorem Word.telescope {x y : Fin n} {w c : ℝ≥0} (word : Word g dist x y w c) :
    height g dist x + w ≤ height g dist y := by
  induction word with
  | nil => simp
  | cons step _ ih =>
    rw [← add_assoc]
    have paid : height g dist _ + _ ≤ height g dist _ := Protected.step_bound (step.protected g dist)
    exact (add_le_add paid le_rfl).trans ih

theorem Word.length_le {x y : Fin n} {w c δ : ℝ≥0} (word : Word g dist x y w c)
    (ds : dist y ≤ dist x+δ) (rs : radius g y ≤ radius g x+δ) :
    w ≤ 5*δ := by
  have cap := word.telescope g dist
  simp only [height,Protected.potential,Protected.triple,Protected.twice] at cap
  exact_mod_cast (show (w : ℝ) ≤ (5:ℝ)*δ from by
    have capR : (dist x:ℝ)+(dist x:ℝ)+(dist x:ℝ)+((radius g x:ℝ)+(radius g x:ℝ))+(w:ℝ) ≤
        (dist y:ℝ)+(dist y:ℝ)+(dist y:ℝ)+((radius g y:ℝ)+(radius g y:ℝ)) := by exact_mod_cast cap
    have dsR : (dist y:ℝ) ≤ (dist x:ℝ)+δ := by exact_mod_cast ds
    have rsR : (radius g y:ℝ) ≤ (radius g x:ℝ)+δ := by exact_mod_cast rs
    linarith)

inductive Run (j : Fin g.bodyCount) : Fin n → Fin n → ℝ≥0 → ℝ≥0 → List (Fin n) → Prop
  | nil {x} (soft : g.owner.get x=some j) : Run j x x 0 0 [x]
  | cons {x y z i w v c vs}
      (edge : Incident (graph es) i x w y) (pos : 0<w) (tight : dist x+w=dist y)
      (tail : g.owner.get x=some j)
      (run : Run j y z v c vs) : Run j x z (w+v) ((w+radius g x+radius g y)+c) (x::vs)

theorem Run.first {j x y w c vs} (run : Run g dist j x y w c vs) : g.owner.get x=some j := by
  cases run <;> assumption

theorem Run.member {j x y w c vs u} (run : Run g dist j x y w c vs) (mem : u∈vs) :
    g.owner.get u=some j ∧ height g dist x ≤ height g dist u := by
  induction run with
  | nil soft =>
    have same := List.mem_singleton.mp mem
    subst u
    exact ⟨soft,le_rfl⟩
  | cons edge pos tight tail run ih =>
    rcases List.mem_cons.mp mem with same | later
    · subst u
      exact ⟨tail,le_rfl⟩
    · exact ⟨(ih later).1,
        (NativeShortestDependencies.edge_height_lt g dist edge pos tight).le.trans (ih later).2⟩

theorem Run.nodup {j x y w c vs} (run : Run g dist j x y w c vs) : vs.Nodup := by
  induction run with
  | nil => simp
  | cons edge pos tight _ run ih =>
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih⟩
    exact (not_le_of_gt (NativeShortestDependencies.edge_height_lt g dist edge pos tight))
      (run.member g dist mem).2

theorem Run.nonempty {j x y w c vs} (run : Run g dist j x y w c vs) : vs ≠ [] := by
  cases run <;> simp

def BodyLimit (t : Nat) : Prop :=
  ∀ j : Fin g.bodyCount, ((List.finRange n).filter fun v => decide (g.owner.get v=some j)).length ≤ t

theorem Run.support {j x y w c vs} (run : Run g dist j x y w c vs) :
    SoftRun (radius g x) (radius g y) w c (vs.length-1) := by
  induction run with
  | nil => exact .nil
  | @cons x y z i u v a members edge _ _ _ run ih =>
    have length : members.length = (members.length-1)+1 := by
      exact (Nat.sub_add_cancel (List.length_pos_iff.mpr (run.nonempty g dist))).symm
    have actual : (x::members).length-1 = (members.length-1)+1 := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [← length]
    rw [actual]
    exact .cons (NativeShortestDependencies.radius_le_of_edge g edge.reverse) ih

theorem Run.count_le {t : Nat} {j x y w c vs}
    (run : Run g dist j x y w c vs) (size : BodyLimit g t) : vs.length-1 ≤ t := by
  let full := (List.finRange n).filter fun v => decide (g.owner.get v=some j)
  have subset : vs ⊆ full := by
    intro u mem
    exact List.mem_filter.mpr ⟨List.mem_finRange u,decide_eq_true (run.member g dist mem).1⟩
  have sz := List.Nodup.length_le_of_subset (run.nodup g dist) subset
  exact (Nat.sub_le ..).trans (sz.trans (size j))

/-- The initial piece can be empty at a hard point. Any nonempty
same-body piece is backed by its list of distinct occupied vertices. -/
inductive Initial : Fin n → Fin n → ℝ≥0 → ℝ≥0 → Nat → Prop
  | nil (x) : Initial x x 0 0 0
  | run {j x y w c vs} : Run g dist j x y w c vs → Initial x y w c (vs.length-1)

theorem Initial.support {x y w c q} (first : Initial g dist x y w c q) :
    SoftRun (radius g x) (radius g y) w c q := by
  cases first with
  | nil => exact .nil
  | run h => exact h.support g dist

theorem Initial.count_le {x y w c q t} (first : Initial g dist x y w c q) (size : BodyLimit g t) :
    q ≤ t := by
  cases first with
  | nil => exact Nat.zero_le _
  | run h => exact h.count_le g dist size

private theorem extend {x y z i w c v q}
    (edge : Incident (graph es) i x w z) (pos : 0<w) (tight : dist x+w=dist z)
    {j : Fin g.bodyCount} (tail : g.owner.get x=some j) (head : g.owner.get z=some j)
    (first : Initial g dist z y v c q) :
    ∃ qs, Initial g dist x y (w+v) ((w+radius g x+radius g z)+c) qs := by
  cases first with
  | nil => exact ⟨_,.run (.cons edge pos tight tail (.nil head))⟩
  | run r =>
    have same := Option.some.inj (head.symm.trans (r.first g dist))
    cases same
    exact ⟨_,.run (.cons edge pos tight tail r)⟩

theorem Word.splitRuns {t : Nat} (size : BodyLimit g t) {x y w c}
    (word : Word g dist x y w c) :
    ∃ z a b v d q, Initial g dist x z a b q ∧ JoinedRuns t v d ∧ w=a+v ∧ c=b+d := by
  have startExternal {x y z : Fin n} {w c a b v d : ℝ≥0} {q : Nat}
      (outer : c ≤ multiple w 5) (head : radius g y ≤ double w)
      (first : Initial g dist y z a b q) (later : JoinedRuns t v d) :
      ∃ r a' b' v' d' q', Initial g dist x r a' b' q' ∧ JoinedRuns t v' d' ∧
        w+(a+v)=a'+v' ∧ c+(b+d)=b'+d' := by
    refine ⟨x,0,0,(w+a)+v,(c+b)+d,0,.nil x,
      .group outer head (first.support g dist) (first.count_le g dist size) later,?_,?_⟩
    · simp only [zero_add, add_assoc]
    · simp only [zero_add, add_assoc]
  induction word with
  | nil x => exact ⟨x,0,0,0,0,0,.nil x,.nil,by simp,by simp⟩
  | cons step _ ih =>
    obtain ⟨z,a,b,v,d,q,first,later,rfl,rfl⟩ := ih
    cases step with
    | internal edge pos tight tail head =>
      obtain ⟨qs,combined⟩ := extend g dist edge pos tight tail head first
      exact ⟨z,_,_,v,d,qs,combined,later,(add_assoc ..).symm,(add_assoc ..).symm⟩
    | external _ _ _ tail head =>
      exact startExternal (Geometry.external_support tail head) head first later
    | hook _ _ =>
      have twiceFive (a : ℝ≥0) : double a ≤ multiple a 5 := by
        have paid := Geometry.multiple_index_mono a (show 2≤5 by decide)
        simpa only [multiple, double, Hardening.Length.add_zero] using paid
      exact startExternal (twiceFive _) le_add_self first later

private theorem multiples_nn (x : ℝ≥0) (n : Nat) : multiple x n = n*x := by
  induction n with
  | zero => simp [multiple]
  | succ n ih =>
    simp only [multiple, ih, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]

/-- Applies to each contiguous protected word independently. The bound
does not charge an extra radius at the last site. -/
theorem Word.support_le {t : Nat} (pos : 1≤t) (size : BodyLimit g t) {x y w c}
    (word : Word g dist x y w c) : c ≤ (12*(t:ℝ≥0))*(w+radius g x) := by
  obtain ⟨z,a,b,v,d,q,first,later,rfl,rfl⟩ := word.splitRuns g dist size
  have paid := Geometry.natural_support_sum pos (first.support g dist) (first.count_le g dist size) later
  simpa only [multiples_nn, Nat.cast_mul, Nat.cast_ofNat] using paid

theorem radius_le_walk {x y : Fin n} {w : ℝ≥0} (path : OriginalWalk (graph es) x y w) :
    radius g y ≤ radius g x+w := by
  induction path with
  | nil => simp
  | snoc _ edge _ ih =>
    simpa only [add_assoc] using
      (NativeShortestDependencies.radius_le_of_edge g edge.reverse).trans (add_le_add ih le_rfl)

theorem Word.length_le_original {x y : Fin n} {w c δ : ℝ≥0} (word : Word g dist x y w c)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (path : OriginalWalk (graph es) x y δ) : w ≤ 5*δ :=
  word.length_le g dist ((metric y).2 _ ((metric x).1.append path)) (radius_le_walk g path)

/-- A sum-reaching exterior edge pays both radii. -/
theorem Step.sum_reaching {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) (pos : 0<w) (tight : dist x+w=dist y)
    (sum : radius g x+radius g y≤w) : Step g dist x y w (w+radius g x+radius g y) :=
  .external edge pos tight ((le_self_add).trans (sum.trans le_add_self))
    ((le_add_self).trans (sum.trans le_add_self))

/-- Either orientation of a separated exterior edge pays both radii. -/
theorem Step.separated {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (graph es) i x w y) (pos : 0<w) (tight : dist x+w=dist y)
    (separated : double (radius g x)≤radius g y ∨ double (radius g y)≤radius g x) :
    Step g dist x y w (w+radius g x+radius g y) := by
  rcases separated with up | down
  · have paid := Geometry.guarded_entry up (NativeShortestDependencies.radius_le_of_edge g edge.reverse)
    exact .external edge pos tight (paid.1.trans le_add_self) paid.2
  · have paid := Geometry.guarded_entry down (NativeShortestDependencies.radius_le_of_edge g edge)
    exact .external edge pos tight paid.2 (paid.1.trans le_add_self)

end UndirectedSSSP.NativeProtectedWords
