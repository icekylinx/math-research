import NativeScopedPlacements
import NativeExtremeAnchors

/-! The first regular adjustment only needs ancestors assigned by actual
numbered operations. An endpoint may keep any ancestor that covers all
its assignments and fits its allowance. No search for the highest
affordable ancestor of every old leaf is required. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularGeometry
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame Side)
open NativePhysicalExtremes (Position fixed extreme site)
open AffordablePlacement (Container joiningUnit)
open OrderedCuts (permits Hierarchy)
open MarkTree (Site)
variable {t : ClockTree}

def Directed (dir : Side) (x : Site t) (p : Position t) : Prop :=
  p=fixed x ∨ match dir with
    | .fixed => False
    | .front => ∃(c : Container t) (on : c.Holds x),p=extreme true c x on
    | .rear => ∃(c : Container t) (on : c.Holds x),p=extreme false c x on

structure Motion (x : Site t) (dir : Side) (allowance : ℝ) where
  position : Position t
  directed : Directed dir x position
  bounded : position.container.height≤allowance

theorem anchored {x : Site t} {dir : Side} {allowance : ℝ} (p : Motion x dir allowance) :
    NativeScopedPlacements.anchor p.position=x := by
  rcases p.directed with eq|moved
  · rw [eq,NativeScopedPlacements.old_anchor]
  · cases dir with
    | fixed => contradiction
    | front => obtain ⟨c,h,eq⟩ := moved;rw [eq,NativeScopedPlacements.moved_anchor]
    | rear => obtain ⟨c,h,eq⟩ := moved;rw [eq,NativeScopedPlacements.moved_anchor]

private theorem joins (c : Container t) (x : Site t) (on : c.Holds x) :
    joiningUnit c (Container.leaf x)=c.height ∧ joiningUnit (Container.leaf x) c=c.height := by
  induction c with
  | here => cases x <;> exact ⟨rfl,rfl⟩
  | left c ih => cases x with | left x => exact ih x on | right => contradiction
  | right c ih => cases x with | right x => exact ih x on | left => contradiction

private theorem refl_ (f : Frame t) (shape : Hierarchy t) (work : ℝ) (p : Position t) :
    permits work (site f p) (site f p) :=
  (OrderedCuts.permits_iff (f.ordered shape) _ _).mpr le_rfl

private theorem trans_ (f : Frame t) (shape : Hierarchy t) {work : ℝ} {x y z : Site f.tree}
    (first : permits work x y) (last : permits work y z) : permits work x z :=
  (OrderedCuts.permits_iff (f.ordered shape) _ _).mpr
    (((OrderedCuts.permits_iff (f.ordered shape) _ _).mp first).trans
      ((OrderedCuts.permits_iff (f.ordered shape) _ _).mp last))

private theorem front_before (f : Frame t) (work : ℝ) (c : Container t) (x y : Site t)
    (onX : c.Holds x) (onY : c.Holds y) :
    permits work (site f (extreme true c x onX)) (site f (fixed y)) := by
  apply NativePhysicalExtremes.strict_order
  rw [(NativePhysicalExtremes.extreme_coords ..).2,(NativePhysicalExtremes.fixed_coords y).2]
  exact (AffordablePlacement.old_between onY).1

private theorem before_rear (f : Frame t) (work : ℝ) (c : Container t) (x y : Site t)
    (onX : c.Holds x) (onY : c.Holds y) :
    permits work (site f (fixed x)) (site f (extreme false c y onY)) := by
  apply NativePhysicalExtremes.strict_order
  rw [(NativePhysicalExtremes.fixed_coords x).2,(NativePhysicalExtremes.extreme_coords ..).2]
  exact (AffordablePlacement.old_between onX).2

theorem tail (f : Frame t) (shape : Hierarchy t) {x : Site t} {dir : Side} {allowance work : ℝ}
    (p : Motion x dir allowance) (safe : dir≠.front→allowance≤work) :
    permits work (site f p.position) (site f (fixed x)) := by
  rcases p.directed with eq|moved
  · rw [eq];exact refl_ f shape work _
  · cases dir with
    | fixed => contradiction
    | front =>
      obtain ⟨c,h,eq⟩ := moved
      rw [eq]
      exact front_before f work c x x h h
    | rear =>
      obtain ⟨c,h,eq⟩ := moved
      have bound := p.bounded.trans (safe (by decide))
      rw [eq,(NativePhysicalExtremes.extreme_coords ..).1] at bound
      rw [eq]
      apply NativePhysicalExtremes.unit_paid f shape
      rw [(NativePhysicalExtremes.extreme_coords ..).1,(NativePhysicalExtremes.fixed_coords x).1,(joins c x h).1]
      exact bound

theorem head (f : Frame t) (shape : Hierarchy t) {x : Site t} {dir : Side} {allowance work : ℝ}
    (p : Motion x dir allowance) (safe : dir≠.rear→allowance≤work) :
    permits work (site f (fixed x)) (site f p.position) := by
  rcases p.directed with eq|moved
  · rw [eq];exact refl_ f shape work _
  · cases dir with
    | fixed => contradiction
    | front =>
      obtain ⟨c,h,eq⟩ := moved
      have bound := p.bounded.trans (safe (by decide))
      rw [eq,(NativePhysicalExtremes.extreme_coords ..).1] at bound
      rw [eq]
      apply NativePhysicalExtremes.unit_paid f shape
      rw [(NativePhysicalExtremes.fixed_coords x).1,(NativePhysicalExtremes.extreme_coords ..).1,(joins c x h).2]
      exact bound
    | rear =>
      obtain ⟨c,h,eq⟩ := moved
      rw [eq]
      exact before_rear f work c x x h h

private theorem fixed_site (f : Frame t) (x : Site t) : site f (fixed x)=NativeExtremeAnchors.anchor f x := by
  induction f with
  | leaf => cases x;rfl
  | fork _ _ _ l r il ir => cases x with
    | left x => exact congrArg (fun z => Site.right (Site.left (Site.left z))) (il x)
    | right x => exact congrArg (fun z => Site.right (Site.left (Site.right z))) (ir x)

def Covers (x y : Site t) (p q : Position t) : Prop :=
  (∃(c : Container t) (onX : c.Holds x),p=extreme true c x onX ∧ c.Holds y) ∨
  (∃(c : Container t) (onY : c.Holds y),q=extreme false c y onY ∧ c.Holds x)

/-- Either the old working test already passes, or one of the actual
assigned endpoint containers covers the opposite old endpoint. Other
operations may raise either endpoint further without harming the test. -/
theorem adjusted (f : Frame t) (shape : Hierarchy t) {x y : Site t} {a b work : ℝ} {sd td : Side}
    (p : Motion x sd a) (q : Motion y td b) (tailSafe : sd≠.front→a≤work)
    (headSafe : td≠.rear→b≤work) (covered : permits work x y ∨ Covers x y p.position q.position) :
    permits work (site f p.position) (site f q.position) := by
  have fromTail := tail f shape p tailSafe
  have toHead := head f shape q headSafe
  rcases covered with old|left|right
  · have anchors : permits work (site f (fixed x)) (site f (fixed y)) := by
      rw [fixed_site,fixed_site]
      apply (NativeOldRegistration.localTest_exact ..).mp
      rw [NativeExtremeAnchors.local_exact]
      exact (NativeOldRegistration.localTest_exact ..).mpr old
    exact trans_ f shape fromTail (trans_ f shape anchors toHead)
  · obtain ⟨c,h,eq,onY⟩ := left
    rw [eq]
    exact trans_ f shape (front_before f work c x y h onY) toHead
  · obtain ⟨c,h,eq,onX⟩ := right
    rw [eq]
    exact trans_ f shape fromTail (before_rear f work c x y onX h)

end UndirectedSSSP.NativeAssignedRegularGeometry
