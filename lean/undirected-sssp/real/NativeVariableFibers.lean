import NativeVariableMetric
import NativeAtomFibers

/-! Actual stored variable-gate clocks identify only endpoints joined
by a zero-cost original route. This includes the genuine zero-cap case;
no positive cap or distinct-role assumption is imposed on callers. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableFibers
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
local notation "points" => NativeCenterLegs.points G ports phase

def certificate := NativeVariableMetric.certificate q limit p index r t read ε eps (NativeAtomRoot.stored cache)

theorem nonnegative {e : NativeLocalSelected.Edge (out).piece.block.size} (listed : e∈(tree).links) : 0≤e.height := by
  obtain ⟨_,_,_,height⟩ := NativeLocalSelected.stored cache (NativeAtomRoot.stored cache) listed
  rw [height]
  exact NNReal.coe_nonneg _

theorem free : NativeZeroFibers.Free (certificate q limit p index r t read ε eps) := by
  apply NativeZeroFibers.free_attach
  intro e listed small
  have height := le_antisymm small (nonnegative q limit p index r t read ε listed)
  have paid := Classical.choose_spec (NativeVariableMetric.physical q limit p index r t read ε eps (NativeAtomRoot.stored cache) listed)
  have bound : (325/(ε:ℝ))*min e.height ((out).value:ℝ)=0 := by
    rw [height,min_eq_left (out).value.coe_nonneg,mul_zero]
  exact le_antisymm (paid.trans_eq bound) (NativeCertificateTrace.nonneg _)

theorem zero_cap (empty : (out).value=0) : (certificate q limit p index r t read ε eps).mass=0 := by
  have paid := NativeVariableMetric.mass q limit p index r t read ε eps (NativeAtomRoot.stored cache)
  have sum : ((tree).links.map (fun e => min e.height ((out).value:ℝ))).sum=0 := by
    apply List.sum_eq_zero
    intro x member
    obtain ⟨e,listed,rfl⟩ := List.mem_map.mp member
    rw [empty,NNReal.coe_zero,min_eq_right (nonnegative q limit p index r t read ε listed)]
  rw [sum,mul_zero] at paid
  exact le_antisymm paid (NativeCertificateTour.Certificate.mass_nonnegative _)

include eps in
/-- Literal equality in the final positive clock, with both original
numbered ports preserved as endpoints of the physical certificate. -/
theorem collapsed (i j : Fin (out).piece.block.size)
    (same : (out).clock.addresses.get i=(out).clock.addresses.get j) :
    ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) points
      (number ((cache).point i)) (number ((cache).point j)),leg.cost=0 := by
  have left := (tree).name_mem NativeBaseCuts.mark (NativeAtomRoot.site cache i)
  have right := (tree).name_mem NativeBaseCuts.mark (NativeAtomRoot.site cache j)
  rw [NativeAtomRoot.name] at left right
  by_cases empty : (out).value=0
  · let cert := certificate q limit p index r t read ε eps
    let leg := cert.route (NativeAtomRoot.joined cache) _ _ left right
    refine ⟨leg,le_antisymm ?_ (NativeCertificateTrace.nonneg leg)⟩
    exact (cert.route_cost (NativeAtomRoot.joined cache) _ _ left right).trans_eq
      (zero_cap q limit p index r t read ε eps empty)
  · have positive : 0<(out).value := lt_of_le_of_ne zero_le (Ne.symm empty)
    have same' := NativeAtomFibers.clipped (out).base (show (1:ℝ≥0)≤(NativeRadialCompiler.parameters q.addresses.size).guard by norm_num [NativeRadialCompiler.parameters])
      positive i j same
    have pair := NativeZeroFibers.fiber (certificate q limit p index r t read ε eps) (NativeAtomRoot.joined cache)
      (NativeAtomRoot.ordered cache) (free q limit p index r t read ε eps) NativeBaseCuts.mark
      (NativeAtomRoot.site cache i) (NativeAtomRoot.site cache j) same'
    rw [NativeAtomRoot.name cache i,NativeAtomRoot.name cache j] at pair
    exact pair

end UndirectedSSSP.NativeVariableFibers
