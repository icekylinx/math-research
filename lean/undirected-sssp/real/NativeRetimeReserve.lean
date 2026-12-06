import NativeRetimeProjection
import NativePhysicalReserveTable

/-! Retiming changes clock units, but leaves the named binary shape intact.
The actual radius postorder, scatter and every numerical reserve lookup
therefore remain identical. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimeReserve
open scoped NNReal
open NativeRetimePayment (Fits backward)
open NativePhysicalReserveTree (Cell run)
open NativePhysicalReserveTable (lookup spare reserve)
open NativeClockBlueprint (size)
open NativeClockGaps (Anchors Leg)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (roads : ∀a b,Leg G pts a b)

theorem size_eq {t u : NativeCappedForest.ClockTree} (fit : Fits t u) : size u=size t := by
  induction fit with
  | leaf => rfl
  | join _ _ _ _ il ir => simp only [size,il,ir]

theorem pass {t u : NativeCappedForest.ClockTree} (fit : Fits t u) (name : Site t→Option A)
    (base : Nat) (tail : List (Nat×Cell A)) :
    run roads u (name ∘ backward fit) base tail=run roads t name base tail := by
  induction fit generalizing base tail with
  | leaf => rfl
  | join _ _ _ _ il ir =>
    simp only [run]
    simp only [Function.comp_def,backward] at il ir ⊢
    rw [il (fun x => name (.left x)),ir (fun x => name (.right x))]

theorem lookup_eq {t u : NativeCappedForest.ClockTree} (fit : Fits t u) (name : Site t→Option A) :
    lookup roads u (name ∘ backward fit)=lookup roads t name := by
  unfold lookup NativePhysicalReserveTable.table
  rw [pass roads fit name,size_eq fit]

theorem spare_eq {t u : NativeCappedForest.ClockTree} (fit : Fits t u) (name : Site t→Option A) :
    spare roads u (name ∘ backward fit)=spare roads t name := by
  funext i
  unfold spare
  rw [lookup_eq roads fit name]

theorem reserve_eq {t u : NativeCappedForest.ClockTree} (fit : Fits t u) (name : Site t→Option A) :
    reserve roads u (name ∘ backward fit)=reserve roads t name := by
  funext i
  unfold reserve
  rw [spare_eq roads fit name]

end UndirectedSSSP.NativeRetimeReserve
