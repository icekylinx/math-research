import NativeEndpointMotion

/-! A body may enter a different body in the same job or move to a
strictly later job. This forest interface preserves that distinction
when it installs physical lane pointers. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeLanePointers
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position fixed)
open NativeScopedPlacements (anchor)
open NativeLaneAnchors (tree)
open NativeOldRegistration (test localTest)
open NativeEndpointMotion (Rear)
open MarkTree (Site)
open OrderedCuts (Location original Hierarchy)
open CompleteNativeGrid (PositiveWidths)
open ProxyCalendar.ObservedForest (barrier)
variable {trees : Nat → ClockTree} {ν : ℝ}

structure Pointer (trees : Nat → ClockTree) where
  root : Nat
  position : Position (trees root)
  lane : Fin 16

def origin (x : Pointer trees) : Location trees := ⟨x.root,anchor x.position⟩

def placed (f : ∀ i,Frame (tree ν (trees i))) (x : Pointer trees) : Location (NativeExtremeAnchors.trees' f) :=
  ⟨x.root,NativeLaneGeometry.physical (f x.root) x.position x.lane⟩

/-- This comparison applies to every pair of independently computed
body placements, including different owners. -/
theorem paid (f : ∀ i, Frame (tree ν (trees i))) (np : 0<ν) (x y : Pointer trees)
    (widths : PositiveWidths (trees x.root)) (shape : Hierarchy (trees x.root))
    (apart : original (origin x)≠original (origin y)) (fee : ℝ) (nn : 0≤fee)
    (old : test fee (origin x) (origin y)=true) (X Y : ℝ)
    (hx : x.position.container.height≤X) (hy : y.position.container.height≤Y) :
    test (max fee (max X Y)) (placed f x) (placed f y)=true := by
  obtain ⟨r,a,i⟩ := x
  obtain ⟨s,b,j⟩ := y
  by_cases eq : r=s
  · subst s
    have distinct : anchor a≠anchor b := fun h => apart (Prod.ext rfl (congrArg OrderedCuts.rank h))
    have prior : localTest fee (anchor a) (anchor b)=true := by simpa [origin,test] using old
    have bound := (NativeEndpointMotion.across (f r) np widths shape a b i j distinct).trans
      (max_le_max ((NativeOldRegistration.localTest_barrier nn _ _).mp prior) (max_le_max hx hy))
    have charge := (NativeOldRegistration.localTest_barrier (nn.trans (le_max_left fee (max X Y))) _ _).mpr bound
    simpa [placed,test] using charge
  · have ahead : r<s := by
      simp [origin,test,eq] at old
      exact of_decide_eq_true old
    simp [placed,test,eq,ahead]

/-- A fixed sender retains its working price into a rear receipt or a
real H. This uses the exact incoming threshold, even at a zero price. -/
theorem incoming (f : ∀ i, Frame (tree ν (trees i))) (np : 0<ν) (x y : Pointer trees)
    (widths : PositiveWidths (trees x.root)) (shape : Hierarchy (trees x.root))
    (apart : original (origin x)≠original (origin y)) (fee : ℝ) (old : test fee (origin x) (origin y)=true)
    (stationary : x.position=fixed (anchor x.position)) (late : Rear (anchor y.position) y.position) :
    test fee (placed f x) (placed f y)=true := by
  obtain ⟨r,a,i⟩ := x
  obtain ⟨s,b,j⟩ := y
  by_cases eq : r=s
  · subst s
    have distinct : anchor a≠anchor b := fun h => apart (Prod.ext rfl (congrArg OrderedCuts.rank h))
    have prior : localTest fee (anchor a) (anchor b)=true := by simpa [origin,test] using old
    have charge := NativeEndpointMotion.fixed_rear (f r) np widths shape fee (anchor a) (anchor b) i j distinct b late prior
    change a=fixed (anchor a) at stationary
    rw [←stationary] at charge
    simpa [placed,test] using charge
  · have ahead : r<s := by
      simp [origin,test,eq] at old
      exact of_decide_eq_true old
    simp [placed,test,eq,ahead]

end UndirectedSSSP.NativeLanePointers
