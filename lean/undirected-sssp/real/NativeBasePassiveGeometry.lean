import NativeBasePassive

/-! Pay the native passive steps from original edge length, radius
order and the body envelopes. A forward DFS placement pays every
tight interior step, including equal adjusted prices. -/
noncomputable section
namespace UndirectedSSSP.NativeBasePassiveGeometry

open scoped NNReal
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedBoundary (cache edges label)
open NativeBasePassive (slot fee key Fits OrderedPayment)
open NativeBodyPaths (Leg)
open NativeRoles (Address)
open NativeOldRegistration (base)
open OriginalOutput (Incident)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters} {ε : ℝ}
  {j : Fin (geometry q params).bodyCount} {x y : Address q.addresses.size} {w : ℝ≥0}

abbrev rad (q : mask.Quotient) (params : Parameters) (x : Address q.addresses.size) : ℝ :=
  ((cache q params).get x.site).radius

private theorem adjusted {x y : Address q.addresses.size} {w : ℝ≥0} (step : Leg (geometry q params) j x w y) :
    key q params (slot x) = (label q x.site : ℝ) - rad q params x + ((cache q params).get x.site).envelope.a.eval/4 ∧
    key q params (slot y) = (label q y.site : ℝ) - rad q params y + ((cache q params).get y.site).envelope.a.eval/4 := by
  have a : x.role ≠ .hard := by
    rcases step.2.2.1 with h | h <;> rw [h] <;> decide
  have b : y.role ≠ .hard := by
    rcases step.2.2.2.1 with h | h | h <;> rw [h] <;> decide
  exact ⟨NativeBasePassive.static_key q params (slot x) a,NativeBasePassive.static_key q params (slot y) b⟩

private theorem envelope {x y : Address q.addresses.size} (hx : NativeBodyPaths.BodySite (geometry q params) j x.site)
    (hy : NativeBodyPaths.BodySite (geometry q params) j y.site) (radii : rad q params x ≤ rad q params y) :
    let A := fun i => ((cache q params).get i).envelope.a.eval
    A x.site ≤ A y.site ∧ A y.site ≤ A x.site + (rad q params y - rad q params x) := by
  let g := geometry q params
  have owned (v : Fin q.addresses.size) (h : NativeBodyPaths.BodySite g j v) : g.owner.get v = some j := by
    simpa only [NativeRoles.table_read] using h.2
  have read (a : Address q.addresses.size) : rad q params a = (g.stage.radii.label a.site : ℝ) := by
    change (((NativeRoles.table g).get a.site).radius : ℝ) = _
    rw [NativeRoles.table_read]
  rw [read,read] at radii
  have order : g.stage.radii.label x.site ≤ g.stage.radii.label y.site := by exact_mod_cast radii
  dsimp only
  rw [read,read]
  exact (NativeShellBudgets.body_envelopes_mono_lipschitz g x.site y.site j (owned _ hx) (owned _ hy) order).1

/-- Exact native memories have zero debt. A radius decrease gains at
least one full edge weight. In either direction the adjusted gain pays
three quarters of the nonnegative slack from the radius triangle. -/
theorem gains (step : Leg (geometry q params) j x w y) :
    key q params (slot x) ≤ key q params (slot y) ∧
    key q params (slot x) + 3*((w : ℝ)+rad q params x-rad q params y)/4 ≤ key q params (slot y) ∧
    (rad q params y ≤ rad q params x → key q params (slot x) + w ≤ key q params (slot y)) := by
  obtain ⟨i,edge⟩ := step.2.2.2.2.1
  obtain ⟨d,previous,next⟩ := step.2.2.2.2.2
  have e1 : label q x.site = d := le_antisymm ((NativeCopiedBoundary.metric q x.site).2 _ previous.1)
    (previous.2 _ (NativeCopiedBoundary.metric q x.site).1)
  have e2 : label q y.site = d+w := le_antisymm ((NativeCopiedBoundary.metric q y.site).2 _ next.1)
    (next.2 _ (NativeCopiedBoundary.metric q y.site).1)
  have tight : (label q x.site : ℝ) + w = (label q y.site : ℝ) := by rw [e1,e2,NNReal.coe_add]
  have triangle : rad q params y ≤ rad q params x + w := by
    have edgeBound := NativeShortestDependencies.radius_le_of_edge (geometry q params) edge.reverse
    simp only [rad,cache,NativeRoles.table_read]
    exact_mod_cast edgeBound
  obtain ⟨first,last⟩ := adjusted step
  rcases le_total (rad q params x) (rad q params y) with rising | falling
  · obtain ⟨increase,_⟩ := envelope step.1 step.2.1 rising
    exact ⟨by linarith,by linarith,by intro lower; linarith⟩
  · obtain ⟨_,spread⟩ := envelope step.2.1 step.1 falling
    exact ⟨by linarith [w.coe_nonneg],by linarith [w.coe_nonneg],by intro _; linarith⟩

private theorem larger_test {trees : Nat → MarkTree.Tree ℝ} (a b : OrderedCuts.Location trees)
    {rate : ℝ} (positive : 0 ≤ rate) (atZero : NativeOldRegistration.test 0 a b = true) :
    NativeOldRegistration.test rate a b = true := by
  unfold NativeOldRegistration.test at atZero ⊢
  split
  · rename_i same
    rw [dite_eq_left same] at atZero
    exact (NativeOldRegistration.localTest_barrier positive _ _).mpr
      (((NativeOldRegistration.localTest_barrier le_rfl _ _).mp atZero).trans positive)
  · rename_i diff
    rwa [dite_eq_right diff] at atZero

theorem forward (step : Leg (geometry q params) j x w y)
    (order : NativeOldRegistration.test 0 ((NativeBaseJobs.F q params ε).location (base x) 0)
      ((NativeBaseJobs.F q params ε).location (base y) 0) = true) :
    Fits q params ε (slot x) w (slot y) :=
  .inr ⟨(gains step).1,larger_test _ _ (sub_nonneg.mpr (gains step).1) order⟩

theorem falling (step : Leg (geometry q params) j x w y) (order : rad q params y ≤ rad q params x)
    (width : fee q params ε (slot x) w (slot y) ≤ (w : ℝ)) : Fits q params ε (slot x) w (slot y) :=
  .inl ((add_le_add le_rfl width).trans ((gains step).2.2 order))

/-- A long interior edge pays the old LCA in either DFS order, using
the true native envelope gain. -/
theorem long (step : Leg (geometry q params) j x w y) (small : ε ≤ 1)
    (large : 4*(rad q params x+rad q params y) ≤ (w : ℝ)) :
    Fits q params ε (slot x) w (slot y) := by
  apply Or.inl
  have first : 0 ≤ rad q params x := ((cache q params).get x.site).radius.coe_nonneg
  have second : 0 ≤ rad q params y := ((cache q params).get y.site).radius.coe_nonneg
  have upper := mul_le_mul_of_nonneg_right small (add_nonneg (add_nonneg first w.coe_nonneg) second)
  have measured : fee q params ε (slot x) w (slot y) =
      ε*(rad q params x+w+rad q params y)/5 := by
    simp only [fee,NNReal.coe_add]
    rfl
  rw [measured]
  linarith [(gains step).2.1]

end UndirectedSSSP.NativeBasePassiveGeometry
