import NativeGraftRetired
import NativeMemoryExteriorMotion

/-! Physical front-group observers may replace the named sentinel on a
strictly forward active hop. This result uses actual scope numbers, not the
observer's own old anchor, lane, or distance. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryActiveObserver
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeLaneAnchors (tree)
open NativeLaneGeometry (physical)
open NativeLanePointers (Pointer placed)
open NativeOldRegistration (test localTest)
open NativePhysicalExtremes (Position)
open OrderedCuts (original)
open CompleteNativeGrid (PositiveWidths)
variable {trees : Nat→ClockTree} {ν : ℝ}

theorem substitute (f : ∀i,Frame (tree ν (trees i))) (np : 0<ν) (a x y : Pointer trees)
    (widths : PositiveWidths (trees x.root)) (home : a.root=x.root)
    (scope : a.position.tick=x.position.tick) (different : x.position.tick≠y.position.tick)
    (apart : original (placed f x)≠original (placed f y)) (zero : test 0 (placed f x) (placed f y)=true) :
    test 0 (placed f a) (placed f y)=true := by
  obtain ⟨i,a,k⟩ := a
  obtain ⟨r,x,j⟩ := x
  obtain ⟨s,y,l⟩ := y
  change i=r at home
  subst i
  by_cases same : r=s
  · subst s
    have cost : localTest 0 (physical (f r) x j) (physical (f r) y l)=true := by simpa [test,placed] using zero
    have direct := (NativeFiberRefinement.zero_iff _ ((f r).positive (NativeLaneAnchors.positive _ np widths)) _ _).mp
      ((NativeOldRegistration.localTest_exact ..).mp cost)
    have earlier : x.tick<y.tick := by
      rcases lt_trichotomy x.tick y.tick with before|tied|after
      · exact before
      · exact (different tied).elim
      · have back := NativePhysicalExtremes.strict_order (f r) _ _ 0 (NativeLaneAnchors.prior ν y x l j after)
        have rank := (NativeFiberRefinement.zero_iff _ ((f r).positive (NativeLaneAnchors.positive _ np widths)) _ _).mp back
        exact (apart (Prod.ext rfl (le_antisymm direct rank))).elim
    have ordered := NativePhysicalExtremes.strict_order (f r) _ _ 0 (NativeLaneAnchors.prior ν a y k l (scope.trans_lt earlier))
    have cal := (NativeOldRegistration.localTest_exact ..).mpr ordered
    simpa [test,placed] using cal
  · change (if h : r=s then _ else decide (r<s))=true at zero ⊢
    rw [dite_eq_right same] at zero ⊢
    exact zero

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster scope)
open NativeMemoryOperating (pointer)
open NativeMemoryRegistration (micro)
open NativeMemoryTargets (direction)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ)
local notation "T" => NativeRoles.table (geometry q p)
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)
local notation "target" => NativeMemoryJobs.targets q p D δ ε

theorem front (a : Handle q D) (listed : a∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (owned : ((T).get a.site).body=some j) (active : direction a.role.role=some true) :
    (target a).position.tick=scope q p D δ ε a := by
  obtain ⟨v,y,_,found⟩ := NativeMemoryJobs.lookup q p D δ ε a listed j owned active
  change (target a).position.tick=AffordablePlacement.front (target a).position.container
  rw [found]
  unfold NativeBodyExtremes.lookup
  have theoremAt {t : ClockTree} (c : AffordablePlacement.Container t) (u : MarkTree.Site t) (h : c.Holds u) :
      (NativePhysicalExtremes.extreme true c u h).tick=AffordablePlacement.front (NativePhysicalExtremes.extreme true c u h).container := by
    have pos := NativePhysicalExtremes.extreme_coords true c u h
    rw [pos.1,pos.2]
    rfl
  exact theoremAt _ _ _

theorem actual (a x y : Handle q D) (listed : a∈roster q p D) (named : x∈roster q p D)
    (head : y∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (oa : ((T).get a.site).body=some j) (ox : ((T).get x.site).body=some j) (oy : ((T).get y.site).body=some j)
    (da : direction a.role.role=some true) (dx : direction x.role.role=some true) (dy : direction y.role.role=some true)
    (home : (point a).tree=(point x).tree) (same : scope q p D δ ε a=scope q p D δ ε x)
    (apart : scope q p D δ ε x≠scope q p D δ ε y)
    (zero : test 0 (point x) (point y)=true) : test 0 (point a) (point y)=true := by
  let i := (point x).tree
  have valid := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp named).2
  have widths := (NativeMemoryJobs.first q p D δ i).positive (D.positive ⟨i,valid⟩)
  have aa := front q p D δ ε a listed j oa da
  have xx := front q p D δ ε x named j ox dx
  have yy := front q p D δ ε y head j oy dy
  apply substitute (NativeMemoryJobs.frames q p D δ ε (micro q)) (NativeMemoryRegistration.micro_positive q)
    (pointer q p D δ ε a) (pointer q p D δ ε x) (pointer q p D δ ε y) widths home (aa.trans (same.trans xx.symm))
    (fun eq => apart (xx.symm.trans (eq.trans yy))) _ zero
  intro equal
  have eq := NativeMemoryJobs.unique q p D δ ε _ x y named head equal
  exact apart (congrArg (scope q p D δ ε) eq)

end UndirectedSSSP.NativeMemoryActiveObserver
