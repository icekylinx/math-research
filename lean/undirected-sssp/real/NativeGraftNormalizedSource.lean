import NativeGraftSourceHierarchy
import NativeGraftPositiveScale
import NativeSubatomScaleSource

/-! The scale-root pass on the genuine installed physical sources.
The sum includes every retained positive merge and every component.
In particular, an inner atom is billed through its own physical links. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftNormalizedSource
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftInnerSources (Shape)
open NativeGraftPositiveScale (view)
open NativeGraftCombinedNames (Count)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε) (C : Nat) (pos : 0<C)
local notation "state" => NativeGraftCombinedRoster.state b
local notation "roots" => NativeMergeHierarchy.forest (state)

def program (t : Shape q) := NativeScaleMass.native C pos (view t)
def bill (t : Shape q) := NativeScaleClocks.allowance none (program C pos t)
def total := ((roots).map (bill C pos)).sum

theorem safe (eps : 0<ε) {r t} (read : (NativeGraftCombinedRoster.state b).trees.get r=some t) :
    NativeScaleMass.Safe C none (program C pos t) :=
  NativeScaleMass.safe C pos _ (NativeGraftPositiveScale.ordered _ (NativeGraftSourceHierarchy.actual b eps read))

theorem bounded (eps : 0<ε) {r t} (read : (NativeGraftCombinedRoster.state b).trees.get r=some t) :
    bill C pos t≤(3+4*(C:ℝ)*(1+335/(ε:ℝ)))*t.links.length :=
  NativeGraftPositiveScale.allowance _ (NativeGraftSourceHierarchy.actual b eps read) _ (by positivity)
    (fun _ mem => (NativeGraftCombinedMetric.priced b eps read mem).2) C pos

theorem aggregate (eps : 0<ε) : total b C pos≤(3+4*(C:ℝ)*(1+335/(ε:ℝ)))*(129*q.addresses.size:Nat) := by
  let ts := NativeMergeHierarchy.forest (NativeGraftCombinedRoster.state b)
  have volume := NativeSubatomScaleSource.volume ts
  have allNames := (NativeForestVolume.all_names (state) (NativeGraftCombinedRoster.valid b eps)).length_eq
  rw [List.length_finRange] at allNames
  have size : Count q≤129*q.addresses.size := by
    have := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
    unfold Count NativeGraftSourceProgram.oldCount
    omega
  have bound : (ts.flatMap Tree.links).length≤129*q.addresses.size := volume.trans (allNames.le.trans size)
  have each (t) (seen : t∈ts) : bill C pos t≤(3+4*(C:ℝ)*(1+335/(ε:ℝ)))*t.links.length := by
    obtain ⟨r,atR⟩ := (NativeMergeHierarchy.mem_forest _ _).mp seen
    exact bounded b C pos eps atR
  exact (NativeSubatomScaleSource.total (bill C pos) _ ts each).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (by positivity))

end UndirectedSSSP.NativeGraftNormalizedSource
