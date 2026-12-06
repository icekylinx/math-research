import NativeVariableFibers
import NativeAtomHosts

/-! Actual registered hard-host geometry for a capped local atom.
The cached selected-tree mass and both endpoint shoulders pay every
representative route without treating a center as its hard host. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableHostMetric
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeVariableCertificates (Node)
open NativeShadowSeeds (seed back)
open NativeLocalCenters (number)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 3000000
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
variable (limit : Nat) (p : NativeVariableCenters.Prepared q (seed q limit) (back q limit))
    (index : NativeAtomCapIndex.Compiled q limit) (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)
    (ε : ℝ≥0) (eps : 0<ε)
local notation "out" => NativeVariableClocks.build q limit p index r t read ε
local notation "cache" => (out).base.cache
local notation "tree" => NativeAtomRoot.tree cache
local notation "ports" => (role q ∘ (out).piece.block.names.get)
local notation "phase" => (fun i => NativePlanningMetric.sigma q (ports i))
local notation "hosts" => NativeAtomHosts.hosts G ports phase

def mass := ((tree).links.map (fun e => min e.height ((out).value:ℝ))).sum
def reserve := (325/(ε:ℝ))*mass q limit p index r t read ε+(10/(ε:ℝ))*((out).value:ℝ)

include eps in
theorem shoulder (i : Fin (out).piece.block.size) :
    (NativeAtomHosts.radius cache i:ℝ)≤(5/(ε:ℝ))*((out).value:ℝ) := by
  have ep : (0:ℝ)<ε := by exact_mod_cast eps
  have paid : (ε:ℝ)/5*(NativeAtomHosts.radius cache i:ℝ)≤((out).value:ℝ) := by
    exact_mod_cast NativeAtomHosts.paid cache i
  calc
    (NativeAtomHosts.radius cache i:ℝ)≤5*((out).value:ℝ)/(ε:ℝ) :=
      (le_div_iff₀ ep).mpr (by nlinarith)
    _=(5/(ε:ℝ))*((out).value:ℝ) := by ring

def route (i j : Fin (out).piece.block.size) : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) hosts i j := by
  have left := (tree).name_mem NativeBaseCuts.mark (NativeAtomRoot.site cache i)
  have right := (tree).name_mem NativeBaseCuts.mark (NativeAtomRoot.site cache j)
  rw [NativeAtomRoot.name] at left right
  let cert := NativeVariableFibers.certificate q limit p index r t read ε eps
  exact NativeAtomHosts.transfer cache phase i j (cert.route (NativeAtomRoot.joined cache) _ _ left right)

theorem diameter (i j : Fin (out).piece.block.size) :
    (route q limit p index r t read ε eps i j).cost≤reserve q limit p index r t read ε := by
  have left := (tree).name_mem NativeBaseCuts.mark (NativeAtomRoot.site cache i)
  have right := (tree).name_mem NativeBaseCuts.mark (NativeAtomRoot.site cache j)
  rw [NativeAtomRoot.name] at left right
  let cert := NativeVariableFibers.certificate q limit p index r t read ε eps
  have path := cert.route_cost (NativeAtomRoot.joined cache) _ _ left right
  have paid := NativeVariableMetric.mass q limit p index r t read ε eps (NativeAtomRoot.stored cache)
  change cert.mass≤(325/(ε:ℝ))*mass q limit p index r t read ε at paid
  have lp := shoulder q limit p index r t read ε eps i
  have rp := shoulder q limit p index r t read ε eps j
  change (NativeAtomHosts.transfer cache phase i j _).cost≤_
  rw [NativeAtomHosts.cost]
  calc
    _≤(5/(ε:ℝ))*((out).value:ℝ)+(325/(ε:ℝ))*mass q limit p index r t read ε+
        (5/(ε:ℝ))*((out).value:ℝ) := add_le_add (add_le_add lp (path.trans paid)) rp
    _=reserve q limit p index r t read ε := by unfold reserve;ring

include eps in
theorem nonnegative : 0≤reserve q limit p index r t read ε := by
  let i : Fin (out).piece.block.size := ⟨0,(out).piece.block.positive⟩
  exact (NativeCertificateTrace.nonneg (route q limit p index r t read ε eps i i)).trans
    (diameter q limit p index r t read ε eps i i)

end UndirectedSSSP.NativeVariableHostMetric
