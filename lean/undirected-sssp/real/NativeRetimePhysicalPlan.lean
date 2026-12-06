import NativeRetimeScaleSafety
import NativeCappedCompiledShape

/-! Every contained physical subtree reads its own posted reserve from
the shared original reserve table. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRetimePhysicalPlan
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeClockGaps (Anchors Leg)
open NativePhysicalReserveTable (number subtree embed)
open NativeRetimeScaleSafety (Fits Static)
open NativeRetimeNormalBuild (Good)
open NativeClockBlueprint (size)
open AffordablePlacement (Container)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def Local (reserve : Nat→ℝ) (roads : ∀a b,Leg G pts a b) (base : Nat) (t : ClockTree) (name : Site t→Option A) :=
  ∀c : Container t,reserve (base+number c)=2*((NativePhysicalReserveTree.data roads (subtree c) (name ∘ embed c)).radius:ℝ)

theorem original_reserve (roads : ∀a b,Leg G pts a b) (t : ClockTree) (name : Site t→Option A) :
    Local (NativePhysicalReserveTable.reserve roads t name) roads 0 t name := by
  intro c
  simp only [Nat.zero_add,NativePhysicalReserveTable.reserve,NativePhysicalReserveTable.spare,NativePhysicalReserveTable.located]

end UndirectedSSSP.NativeRetimePhysicalPlan
