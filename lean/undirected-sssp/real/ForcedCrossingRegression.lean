import NativeSelectedPaths
import NativeReference
import Mathlib.Tactic.FinCases

/-! A seven-vertex tree whose shortest paths cannot satisfy the
hard-only routes used by the forward-crossing special case. -/

namespace UndirectedSSSP.ForcedCrossingRegression

open scoped NNReal
open OriginalOutput (Edge Incident Walk OriginalWalk IsDistance)

def edges (W : ℝ≥0) : OriginalSSSP.Edges 7 6 :=
  ⟨#[⟨0,1,1⟩,⟨1,2,W⟩,⟨2,3,1⟩,⟨3,4,1⟩,⟨3,5,1⟩,⟨3,6,1⟩],rfl⟩

def numbered (W : ℝ≥0) : OriginalMarks.Original 7 6 :=
  fun i => ⟨((edges W).get i).left,((edges W).get i).weight,((edges W).get i).right⟩

abbrev graph (W : ℝ≥0) := OriginalSSSP.Graph (edges W)

@[simp] theorem numbered_graph (W : ℝ≥0) : NativeSelectedPaths.graph (numbered W) = graph W := by
  funext i
  exact congrArg some (Vector.getElem_ofFn i.isLt)

theorem mark_threshold : Accounting.blockSize 7 = 4 := by decide

def hard (v : Fin 7) : Prop := v = 0 ∨ v = 3

def distance (W : ℝ≥0) (v : Fin 7) : ℝ≥0 :=
  (⟨#[0,1,1+W,1+W+1,1+W+1+1,1+W+1+1,1+W+1+1],rfl⟩ : Vector ℝ≥0 7).get v

private theorem oriented (W : ℝ≥0) (i : Fin 6) :
    let e := (edges W).get i
    Incident (graph W) i e.left e.weight e.right :=
  ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

private theorem endpoints {W w : ℝ≥0} {i : Fin 6} {x y : Fin 7}
    (step : Incident (graph W) i x w y) :
    ((edges W).get i).weight = w ∧
      ((((edges W).get i).left = x ∧ ((edges W).get i).right = y) ∨
        (((edges W).get i).left = y ∧ ((edges W).get i).right = x)) := by
  obtain ⟨e,seen,price,ends⟩ := step
  obtain rfl : (edges W).get i = e := Option.some.inj seen
  exact ⟨price,ends⟩

private theorem add_nonnegative (a b : ℝ≥0) : a ≤ a+b := by
  simpa only [add_zero] using add_le_add_right (show 0 ≤ b from zero_le) a

private theorem edge_bound {W w : ℝ≥0} {i : Fin 6} {x y : Fin 7}
    (step : Incident (graph W) i x w y) : distance W y ≤ distance W x + w := by
  obtain ⟨rfl,ends⟩ := endpoints step
  fin_cases i <;> rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals simp [edges,distance,Vector.get]
  all_goals exact (add_nonnegative _ _).trans (add_nonnegative _ _)

private theorem attained (W : ℝ≥0) (v : Fin 7) : OriginalWalk (graph W) 0 v (distance W v) := by
  have a : OriginalWalk (graph W) 0 1 1 := by
    simpa only [zero_add] using
      (show OriginalWalk (graph W) 0 1 (0+1) from .snoc .nil (oriented W 0) trivial)
  have b : OriginalWalk (graph W) 0 2 (1+W) := .snoc a (oriented W 1) trivial
  have h : OriginalWalk (graph W) 0 3 (1+W+1) := .snoc b (oriented W 2) trivial
  fin_cases v
  · exact (Walk.nil : OriginalWalk (graph W) 0 0 0)
  · exact a
  · exact b
  · exact h
  · exact .snoc h (oriented W 3) trivial
  · exact .snoc h (oriented W 4) trivial
  · exact .snoc h (oriented W 5) trivial

private theorem lower {W : ℝ≥0} {v : Fin 7} {w : ℝ≥0}
    (p : OriginalWalk (graph W) 0 v w) : distance W v ≤ w := by
  induction p with
  | nil => rfl
  | snoc p e _ ih => exact (edge_bound e).trans (add_le_add_left ih _)

theorem shortest (W : ℝ≥0) (v : Fin 7) : IsDistance (graph W) 0 v (distance W v) :=
  ⟨attained W v,fun _ p => lower p⟩

private theorem hard_incident_impossible {W w : ℝ≥0} {i : Fin 6} {x y : Fin 7}
    (e : Incident (graph W) i x w y) (tail : hard x) (head : hard y) : False := by
  obtain ⟨_,ends⟩ := endpoints e
  fin_cases i <;> rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | solve | simp [hard,edges,Vector.get] at tail | simp [hard,edges,Vector.get] at head

theorem no_hard_route (W : ℝ≥0) (d : ℝ≥0) :
    ¬ Walk (graph W) (fun x _ y => hard x ∧ hard y) 0 3 d := by
  intro route
  cases route with
  | snoc _ last allowed => exact hard_incident_impossible last allowed.1 allowed.2

theorem last_crossing (W : ℝ≥0) {x : Fin 7} {i : Fin 6} {p w : ℝ≥0}
    (prefixWalk : OriginalWalk (graph W) 0 x p) (last : Incident (graph W) i x w 2)
    (tight : p+w = distance W 2) : x = 1 ∧ i = 1 := by
  obtain ⟨rfl,ends⟩ := endpoints last
  have price := lower prefixWalk
  fin_cases i <;> rcases ends with ⟨rfl,entered⟩ | ⟨entered,rfl⟩ <;>
    simp [edges,distance,Vector.get] at entered price tight ⊢
  exact False.elim (by
    have bound := add_le_add_left price (1 : ℝ≥0)
    rw [tight] at bound
    have extra : 1+W < 1+W+1+1 :=
      (lt_add_of_pos_right (1+W) (by norm_num : (0:ℝ≥0) < 1)).trans_le (add_nonnegative _ _)
    exact (not_le_of_gt extra) bound)

private theorem no_loop {W w : ℝ≥0} {i : Fin 6} {x : Fin 7}
    (e : Incident (graph W) i x w x) : False := by
  obtain ⟨_,ends⟩ := endpoints e
  fin_cases i <;> rcases ends with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp [edges,Vector.get] at h

private theorem singleton_suffix {W q : ℝ≥0} {v : Fin 7}
    (path : Walk (graph W) (fun x _ y => x = 2 ∧ y = 2) v 2 q) : v = 2 ∧ q = 0 := by
  cases path with
  | nil => exact ⟨rfl,rfl⟩
  | snoc _ step allowed =>
    obtain ⟨rfl,_⟩ := allowed
    exact False.elim (no_loop step)

private theorem weaken {W : ℝ≥0} {allowed permitted : Fin 7 → Fin 6 → Fin 7 → Prop}
    {s v : Fin 7} {d : ℝ≥0} (path : Walk (graph W) allowed s v d)
    (map : ∀ {x i y}, allowed x i y → permitted x i y) : Walk (graph W) permitted s v d := by
  induction path with
  | nil => exact .nil
  | snoc _ e current ih => exact .snoc ih e (map current)

theorem rejects_hardRoute (W : ℝ≥0) {k : Nat}
    {p : OriginalMarks.Prepared (numbered W) (0 : Fin 7) k}
    {geometry : HardeningPipeline.Geometry (numbered W) p} (C : NativeSelectedPaths.Context geometry)
    (marks : ∀ v, NativeSelectedPaths.IsHard geometry v ↔ hard v) :
    ¬ NativeSelectedPaths.ForwardCover C := by
  intro cover
  have ready := cover.hardRoute 3 (distance W 3) ((marks 3).mpr (.inr rfl))
    (by rw [numbered_graph]; exact shortest W 3)
  rw [numbered_graph] at ready
  exact no_hard_route W _ (weaken ready (fun ok => ⟨(marks _).mp ok.1,(marks _).mp ok.2.1⟩))

theorem rejects_softLast (W : ℝ≥0) {k : Nat}
    {p : OriginalMarks.Prepared (numbered W) (0 : Fin 7) k}
    {geometry : HardeningPipeline.Geometry (numbered W) p} (C : NativeSelectedPaths.Context geometry)
    (marks : ∀ v, NativeSelectedPaths.IsHard geometry v ↔ hard v)
    (j : Fin geometry.bodyCount) (single : ∀ v, geometry.owner.get v = some j ↔ v = 2) :
    ¬ NativeSelectedPaths.ForwardCover C := by
  intro cover
  have best : IsDistance (NativeSelectedPaths.graph (numbered W)) 0 2 (distance W 2) := by
    rw [numbered_graph]
    exact shortest W 2
  obtain ⟨x,y,i,a,q,marked,atY,prefixWalk,last,suffix,price⟩ :=
    cover.softLast 2 j (distance W 2) ((single 2).mpr rfl) best
  have eq := (single y).mp atY
  subst y
  rw [numbered_graph] at prefixWalk last suffix
  have fixed : Walk (graph W) (fun u _ v => u = 2 ∧ v = 2) 2 2 q := by
    exact weaken suffix (fun allowed => ⟨(single _).mp allowed.1,(single _).mp allowed.2⟩)
  have zero := (singleton_suffix fixed).2
  rw [zero,add_zero] at price
  have tail := (last_crossing W prefixWalk last price).1
  rw [tail] at marked
  simpa [hard] using (marks 1).mp marked

/-- The existing checked reference returns the exact label vector on this
fixture, including and beyond the forced soft-to-soft crossing. -/
theorem checked_labels (W : ℝ≥0) (v : Fin 7) :
    (NativeReference.solve (edges W) 0).labels.get v = some (distance W v) := by
  rw [NativeReference.solve_labels]
  have valid := OriginalSSSP.solve_valid (edges W) 0
  obtain ⟨value,found,_⟩ := valid.bound_every_walk (attained W v)
  have exactLabel := valid.exact found
  have eq := le_antisymm (exactLabel.2 _ (attained W v)) ((shortest W v).2 _ exactLabel.1)
  exact eq ▸ found

end UndirectedSSSP.ForcedCrossingRegression
