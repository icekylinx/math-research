import NativeBaseLowSuffix
import NativeBaseEntryFunding

/-! The ordinary geometry's original-index output after low host and
passive suffix induction. The remaining local comparisons concern
short active parents, unfinanced final exterior entries and original
body incidences whose known passive price gain is below their support. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeBaseLowOutput
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedBoundary (cache edges label)
open NativeBaseReentries (rad width PaysAt)
open NativeBaseLowHosts (cap LowOrHard)
open NativeBasePassive (slot fee key Fits)
open NativeBaseLastEntry (Pays)
open NativeBaseEntryFunding (Within grant)
open NativeBaseJobs (F)
open NativeOldRegistration (base)
open NativeBaseLowSuffix (Shares last)
open OriginalOutput (Incident)
open NativeRoles (Address)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {p : Parameters} {ε : ℝ}

/-- The native passive memory gains the larger of the radial slack
and the full edge weight on a falling incidence. -/
def credit (q : mask.Quotient) (p : Parameters) (x : Address q.addresses.size) (w : ℝ≥0) (y : Address q.addresses.size) : ℝ :=
  let a := rad q p x.site
  let b := rad q p y.site
  max (3*((w:ℝ)+a-b)/4) (if b≤a then (w:ℝ) else 0)

def Financed (q : mask.Quotient) (p : Parameters) (ε : ℝ) (x : Address q.addresses.size) (w : ℝ≥0) (y : Address q.addresses.size) :=
  fee q p ε (slot x) w (slot y) ≤ credit q p x w y ∨ NativeOldRegistration.test (credit q p x w y)
    ((F q p ε).location (base x) 0) ((F q p ε).location (base y) 0) = true

theorem gain {j : Fin (geometry q p).bodyCount} {x y : Address q.addresses.size} {w : ℝ≥0}
    (leg : NativeBodyPaths.Leg (geometry q p) j x w y) :
    0 ≤ credit q p x w y ∧ key q p (slot x) + credit q p x w y ≤ key q p (slot y) := by
  obtain ⟨monotone,slack,falling⟩ := NativeBasePassiveGeometry.gains (q := q) (params := p) leg
  change rad q p y.site ≤ rad q p x.site → _ at falling
  change key q p (slot x) + 3*((w:ℝ)+rad q p x.site-rad q p y.site)/4 ≤ key q p (slot y) at slack
  dsimp only [credit]
  by_cases down : rad q p y.site≤rad q p x.site
  · rw [ite_eq_left down,add_max]
    exact ⟨w.coe_nonneg.trans (le_max_right ..),max_le slack (falling down)⟩
  · rw [ite_eq_right down,add_max,add_zero]
    exact ⟨le_max_right ..,max_le slack monotone⟩

private theorem grow {trees : Nat → MarkTree.Tree ℝ} (a b : OrderedCuts.Location trees)
    {low high : ℝ} (nn : 0≤low) (order : low≤high) (test : NativeOldRegistration.test low a b = true) :
    NativeOldRegistration.test high a b = true := by
  unfold NativeOldRegistration.test at test ⊢
  split
  · rename_i same
    rw [dite_eq_left same] at test
    exact (NativeOldRegistration.localTest_barrier (nn.trans order) _ _).mpr
      (((NativeOldRegistration.localTest_barrier nn _ _).mp test).trans order)
  · rename_i apart
    rwa [dite_eq_right apart] at test

theorem interior {j : Fin (geometry q p).bodyCount} {x y : Address q.addresses.size} {w : ℝ≥0}
    (leg : NativeBodyPaths.Leg (geometry q p) j x w y) (funds : Financed q p ε x w y) : Fits q p ε (slot x) w (slot y) := by
  obtain ⟨nn,room⟩ := gain (q := q) (p := p) leg
  rcases funds with full | test
  · exact .inl ((add_le_add le_rfl full).trans room)
  · have enough : credit q p x w y ≤ key q p (slot y) - key q p (slot x) := by linarith
    exact .inr ⟨by linarith,grow _ _ nn enough test⟩

/-- Local facts about original input edges for the ordinary (one-root)
merge geometry. Every field excludes the cases already paid by the
real grant, the full support, or the lower hard-host clock. -/
structure Short (q : mask.Quotient) (p : Parameters) (ε : ℝ) : Prop where
  active : ∀ v (away : v≠q.source), ¬ Shares q p v away → let e := NativeCopiedBoundary.parent q v away
    ((edges q).get e.id).weight < 4*(rad q p e.tail+rad q p v) →
    (LowOrHard q p e.tail → ((edges q).get e.id).weight < 2*rad q p v) →
    PaysAt q p ε (cap q p e.tail) e.tail ((edges q).get e.id).weight v
  exterior : ∀ v (away : v≠q.source) j (owned : (geometry q p).owner.get v=some j)
    (same : (geometry q p).owner.get (NativeCopiedBoundary.parent q v away).tail=some j), NativeBaseLowHosts.low q p v=true →
    let c := (last q p v away j owned same).val
    (c.weight:ℝ) < 4*(rad q p c.tail+rad q p c.head) →
    (LowOrHard q p c.tail → (c.weight:ℝ) < 2*rad q p c.head) →
    (((cache q p).get c.tail).hard=false → NativeGrouping.before (geometry q p).stage.old.label c.tail c.head=true →
      ¬ Within q p ε c.tail c.weight c.head (grant q p c.head/16)) →
    Pays q p ε (cap q p c.tail) c.tail c.weight c.head
  passive : ∀ j {x y : Address q.addresses.size} {w : ℝ≥0}, NativeBodyPaths.Leg (geometry q p) j x w y →
    (w:ℝ) < 4*(rad q p x.site+rad q p y.site) → Financed q p ε x w y

/-- Checking the original-edge witnesses of the actual solver. The
protected induction simultaneously handles an arbitrary number of
entries, the nearest hard hosts and each positive passive suffix. -/
theorem paper_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (ε : ℝ) (ep : 0 < ε) (small : ε ≤ 1/32) (compare : DecidableLE ℝ) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    let p := NativeRadialCompiler.parameters q.addresses.size
    Short q p ε → OutputChecker.check (NativeBaseJobs.solve es s p ε ep compare) s = true := by
  intro q p input
  have guard : 1 ≤ p.guard := by norm_num [p,NativeRadialCompiler.parameters]
  have direct (v : Fin q.addresses.size) (away : v≠q.source) (outside : ¬ Shares q p v away) :
      let e := NativeCopiedBoundary.parent q v away
      PaysAt q p ε (cap q p e.tail) e.tail ((edges q).get e.id).weight v := by
    intro e
    by_cases large : 4*(rad q p e.tail+rad q p v) ≤ ((edges q).get e.id).weight
    · exact NativeBaseLowHosts.earlier_payment (q := q) (p := p) (NativeBaseLowHosts.cap_le_limit q p e.tail)
        (NativeBaseReentries.long q p ε (small.trans (by norm_num)) e.id e.tight large
          (fun soft => (NativeBaseReentries.paper_bounds q e.tail soft).1) (fun soft => (NativeBaseReentries.paper_bounds q v soft).2))
    by_cases lower : LowOrHard q p e.tail ∧ 2*rad q p v ≤ ((edges q).get e.id).weight
    · exact NativeBaseLowHosts.low_edge q p ε small lower.1 e.id e.edge e.tight lower.2 (fun soft => (NativeBaseReentries.paper_bounds q v soft).2)
    exact input.active v away outside (lt_of_not_ge large) (fun lo => lt_of_not_ge (fun wide => lower ⟨lo,wide⟩))
  have enter (v : Fin q.addresses.size) (away : v≠q.source) (j : Fin (geometry q p).bodyCount)
      (owned : (geometry q p).owner.get v=some j) (both : (geometry q p).owner.get (NativeCopiedBoundary.parent q v away).tail=some j)
      (low : NativeBaseLowHosts.low q p v=true) : let c := (last q p v away j owned both).val
      Pays q p ε (cap q p c.tail) c.tail c.weight c.head := by
    intro c
    by_cases large : 4*(rad q p c.tail+rad q p c.head) ≤ c.weight
    · exact NativeBaseEntryFunding.span q ε small c.edge c.first j c.inside (.inl large)
    by_cases lower : LowOrHard q p c.tail ∧ 2*rad q p c.head ≤ c.weight
    · exact NativeBaseEntryFunding.span q ε small c.edge c.first j c.inside (.inr lower)
    by_cases granted : ((cache q p).get c.tail).hard=false ∧ NativeGrouping.before (geometry q p).stage.old.label c.tail c.head=true ∧
        Within q p ε c.tail c.weight c.head (grant q p c.head/16)
    · exact NativeBaseEntryFunding.ascent q ε c.edge c.first j c.inside c.outside granted.1 (lt_of_not_ge large) granted.2.1 granted.2.2
    exact input.exterior v away j owned both low (lt_of_not_ge large) (fun lo => lt_of_not_ge (fun wide => lower ⟨lo,wide⟩))
      (fun soft order fee => granted ⟨soft,order,fee⟩)
  have inside (j : Fin (geometry q p).bodyCount) {x w y} (leg : NativeBodyPaths.Leg (geometry q p) j x w y) : Fits q p ε (slot x) w (slot y) := by
    by_cases large : 4*(rad q p x.site+rad q p y.site) ≤ (w:ℝ)
    · exact NativeBasePassiveGeometry.long (q := q) (params := p) leg (small.trans (by norm_num)) large
    exact interior (q := q) (p := p) leg (input.passive j leg (lt_of_not_ge large))
  apply NativeStationOutput.checked compare (NativeBaseTiming.layout q p ε ep) (fun _ => 0)
    (fun v => (NativeBaseLowSuffix.reached (q := q) (p := p) (ep := ep) compare guard small
      (fun v soft => (NativeBaseReentries.paper_bounds q v soft).1) direct enter inside v).map (fun st => st.toTimed.toStation))
    (fun _ _ _ => rfl)
  intro e writer
  exact NativeBaseForest.installed (geometry q p) ε ep.le p.guard guard (fun a => a.role.index.val)
    (NativeCopiedBoundary.request e writer) (NativeCopiedBoundary.request_generated e writer)

end UndirectedSSSP.NativeBaseLowOutput
