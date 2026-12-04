import NativeZeroFibers

/-! Capping at a positive height keeps distinct positive clock leaves.
The only identified sites are the already certified zero fibers. -/
noncomputable section
namespace UndirectedSSSP.NativeClockProjection
open MarkTree (Site)
open NativeCappedForest (ClockTree cap capSite)
open NativeAtomMerges (view project)
open NativeZeroFibers (Identified)

theorem cap_injective (h : ℝ) (t : ClockTree) : Function.Injective (capSite h (tree:=t)) := by
  induction t with
  | vertex b => intro a b _;cases a;cases b;rfl
  | join l w r il ir =>
    intro a b same
    cases a <;> cases b
    · exact congrArg Site.left (il (Site.left.inj same))
    · cases same
    · cases same
    · exact congrArg Site.right (ir (Site.right.inj same))

def Injective {t : ClockTree} (v : NativeAtomMerges.View t) := Function.Injective v.site

theorem positive (t : ClockTree) (widths : CompleteNativeGrid.PositiveWidths t) : Injective (view t) := by
  induction t with
  | vertex b => intro a b _;cases a;cases b;rfl
  | join l w r il ir =>
    rw [view,dite_eq_left widths.1]
    intro a b same
    cases a <;> cases b
    · exact congrArg Site.left (il widths.2.1 (Site.left.inj same))
    · cases same
    · cases same
    · exact congrArg Site.right (ir widths.2.2 (Site.right.inj same))

theorem clipped {t : ClockTree} (widths : CompleteNativeGrid.PositiveWidths t) (h : ℝ) (hp : 0<h)
    (a b : Site t) (same : project (capSite h a)=project (capSite h b)) : a=b :=
  cap_injective h t (positive (cap h t) (NativeCappedForest.cap_positive hp t widths) same)

end UndirectedSSSP.NativeClockProjection
