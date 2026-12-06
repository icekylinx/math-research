import NativeVariableClocks
import NativeVariablePhases
import NativeLocalMetric
import NativeCappedMass

/-! Close the physical/clock ratio on every genuine selected link of
the actual capped variable-gate atom. The constant is independent of
the graph, local atom size, gate, and input weight spread. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableMetric
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeVariableCertificates (Node)
open NativeShadowSeeds (seed back)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 2400000
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
variable (limit : Nat) (p : NativeVariableCenters.Prepared q (seed q limit) (back q limit))
    (index : NativeAtomCapIndex.Compiled q limit) (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)
    (ε : ℝ≥0) (eps : 0<ε)
local notation "out" => NativeVariableClocks.build q limit p index r t read ε
local notation "cache" => (out).base.cache
local notation "ports" => (role q ∘ (out).piece.block.names.get)
local notation "phase" => (fun i => NativePlanningMetric.sigma q (ports i))
local notation "points" => NativeCenterLegs.points G ports phase

include eps in
theorem physical {root : Fin ((out).piece.block.size+(out).piece.block.size)}
    {tree : NativeLocalSelected.Tree (out).piece.block.size}
    (stored : (cache).state.trees.get root=some tree)
    {e : NativeLocalSelected.Edge (out).piece.block.size} (present : e∈tree.links) :
    ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) points e.tail e.head,
      leg.cost≤(325/(ε:ℝ))*min e.height ((out).value:ℝ) := by
  have phases (row) (inside : row∈(cache).links) :
      |NativeCenterLegs.offset phase row.head-NativeCenterLegs.offset phase row.tail|≤4*(row.cost:ℝ) := by
    rw [NativeLocalSelected.all cache] at inside
    exact NativeVariablePhases.plan q p r t read ε (out).value row inside
  have bounds (row) (inside : row∈(cache).links) : (ε/5)*row.cost≤13*(out).value := by
    rw [NativeLocalSelected.all cache] at inside
    exact NativeVariableCaps.plan q limit p index r t read ε row inside
  obtain ⟨leg,paid⟩ := NativeLocalMetric.paid cache phase 4 13 eps (by norm_num) phases bounds stored present
  refine ⟨leg,?_⟩
  have same : ((((1+4:ℝ≥0):ℝ)*((13:ℝ≥0):ℝ))/((ε:ℝ)/5))=325/(ε:ℝ) := by
    norm_num
    ring
  rwa [same] at paid

def certificate {root : Fin ((out).piece.block.size+(out).piece.block.size)}
    {tree : NativeLocalSelected.Tree (out).piece.block.size}
    (stored : (cache).state.trees.get root=some tree) :
    NativeCertificateTour.Certificate (NativeSelectedPaths.graph q.numerical) points tree :=
  NativeCertificateTour.attach tree (fun _e present => Classical.choose (physical q limit p index r t read ε eps stored present))

theorem mass {root : Fin ((out).piece.block.size+(out).piece.block.size)}
    {tree : NativeLocalSelected.Tree (out).piece.block.size}
    (stored : (cache).state.trees.get root=some tree) :
    (certificate q limit p index r t read ε eps stored).mass≤
      (325/(ε:ℝ))*(tree.links.map (fun e => min e.height ((out).value:ℝ))).sum :=
  NativeCappedMass.bound tree _ _ _ (fun _e present =>
    Classical.choose_spec (physical q limit p index r t read ε eps stored present))

include eps in
theorem zero {root : Fin ((out).piece.block.size+(out).piece.block.size)}
    {tree : NativeLocalSelected.Tree (out).piece.block.size}
    (stored : (cache).state.trees.get root=some tree)
    {e : NativeLocalSelected.Edge (out).piece.block.size} (present : e∈tree.links) (height : e.height=0) :
    ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) points e.tail e.head,leg.cost=0 := by
  obtain ⟨leg,paid⟩ := physical q limit p index r t read ε eps stored present
  rw [height,min_eq_left (out).value.coe_nonneg,mul_zero] at paid
  exact ⟨leg,le_antisymm paid (NativeCertificateTrace.nonneg leg)⟩

end UndirectedSSSP.NativeVariableMetric
