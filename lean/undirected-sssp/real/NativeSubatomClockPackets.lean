import NativeDiscoveryPacketCatalog
import NativeSubatomClockForest

/-! Original-graph packets for the ordinary subatom's actual
normalized parents. Their exact time differences, spare radii and
widths are obtained from the compiled rows and indexed bridge sums. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockPackets
open scoped NNReal BigOperators
open NativeMergeHierarchy (Link Tree)
open NativeGroupKeys (Member)
open NativeLocalGatePass (Price)
open NativeGroupProjection (address)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "H" => NativeSubatomClockRouting.price es conn s j C pos
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "weight" => NativeSubatomClockDispatch.weight es conn s j
local notation "fee" => fun e => NativeSubatomScaleSource.fee es conn s j e.id
local notation "cache" => NativeSubatomClockDispatch.prepare es conn s j C pos
local notation "full" => NativeSubatomClockPhysical.preorder es conn s j C pos
local notation "legs" => NativeSubatomClockPhysical.edges es conn s j C pos

theorem weights (i : Fin (NativeSubatomProgram.rows es conn s j).length) : ((plan).get i).cost=(weight i:Price) := by
  rw [NativeSubatomPlanningLegs.read]
  rfl

def directory :=
  NativeDiscoveryPacketCatalog.parent E at_ H plan weight fee U cache legs
    (fun r t h e used => (NativeSubatomClockPhysical.paid es conn s j C pos r t h e used).le)
    (fun i => ⟨NativeSubatomPlanningLegs.occurrence es conn s j i,NativeSubatomPlanningLegs.cost es conn s j i⟩)
    full (NativeSubatomClockRouting.finite es conn s j C pos) (weights es conn s j)

end UndirectedSSSP.NativeSubatomClockPackets
