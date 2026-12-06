import NativeScaleDivergence
import NativeNumericReserves

/-! Binary callback marking and scale-metric erasure. Ordering and total
physical length use the same internal entries as the scale assignment. -/
noncomputable section
namespace UndirectedSSSP.NativePhysicalRetime
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativePhysicalReserveTree (Cell)
open NativeScaleRoots (Metric)
open NativeMergeHierarchy (Tree)
open MarkTree (Site)
variable {A : Type*}
abbrev T := Tree 2 Unit Metric
def flag (x : Fin 2) := decide (x=1)
def leaf (b : Bool) : Fin 2 := if b then 1 else 0
theorem mark (b : Bool) : flag (leaf b)=b := by cases b <;> decide

def original : T→ClockTree
  | .leaf x => .vertex (flag x)
  | .join l e r => .join (original l) e.height.height (original r)

theorem below (t : T) {w : ℝ} (bound : OrderedCuts.Below w (original t)) : NativeScaleMass.Below t w := by
  cases t with
  | leaf => intro _ absent;contradiction
  | join l e r =>
    intro m got
    obtain rfl := Option.some.inj got
    exact bound.1

theorem ordered (t : T) (ord : OrderedCuts.Hierarchy (original t)) : NativeScaleMass.Ordered t := by
  induction t with
  | leaf => trivial
  | join l e r il ir => exact ⟨below l ord.1,below r ord.2.1,il ord.2.2.1,ir ord.2.2.2⟩

def metricMass : T→ℝ
  | .leaf _ => 0
  | .join l e r => (e.height.length:ℝ)+metricMass l+metricMass r

end UndirectedSSSP.NativePhysicalRetime
