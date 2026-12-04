import NativeGraftSourceProgram
import NativeGraftScheduleCheck

/-! One common preorder for both relocations. Only original callback
source IDs are exposed to the memory job. Auxiliary physical vertices
remain available to the metric cache, and the inert slot is last. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftSourceSchedule
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftSourceProgram (oldCount)
open NativeGraftScheduleCheck (lower checked)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
def oldOrder : List (Fin (oldCount q)) :=
  let sites := (NativePhysicalPreorder.run (NativeGraftCombinedRoster.state b)).sites
  sites.filterMap (lower (oldCount q) _)

def order : List (Fin (oldCount q+1)) := ((checked (oldOrder b)).map Fin.castSucc)++[Fin.last (oldCount q)]

theorem complete : (order b).Perm (List.finRange (oldCount q+1)) := by
  rw [List.finRange_succ_last]
  exact ((NativeGraftScheduleCheck.complete (oldOrder b)).map Fin.castSucc).append_right _

end UndirectedSSSP.NativeGraftSourceSchedule
