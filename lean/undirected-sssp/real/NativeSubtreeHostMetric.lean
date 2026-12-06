import NativeVariableHostMetric
import NativeLocalShoulders
import NativeSubtreeMasses

/-! The actual hard-host diameter of each local selected subtree is
paid by that subtree's capped link mass. All masses are materialized
once, and subsequent queries only read its original preorder slot. -/
noncomputable section
namespace UndirectedSSSP.NativeSubtreeHostMetric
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
local notation "LocalNode" => NativeCertificateRestrictions.Node tree

def mass (u : LocalNode) := (u.tree.links.map (fun e => min e.height ((out).value:ℝ))).sum

theorem nonnegative (u : LocalNode) : 0≤mass q limit p index r t read ε u := by
  apply List.sum_nonneg
  intro z listed
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp listed
  exact NativeLocalShoulders.nonnegative cache (NativeAtomRoot.stored cache) (NativeLocalShoulders.links u seen)

include eps in
theorem shoulder (u : LocalNode) (i j : Fin (out).piece.block.size)
    (left : number ((cache).point i)∈u.tree.leaves) (right : number ((cache).point j)∈u.tree.leaves)
    (different : i≠j) :
    (NativeAtomHosts.radius cache i:ℝ)≤(5/(ε:ℝ))*mass q limit p index r t read ε u := by
  have ep : (0:ℝ)<ε := by exact_mod_cast eps
  have paid := NativeLocalShoulders.subtree cache u i j left right different
  change (ε:ℝ)/5*(NativeAtomHosts.radius cache i:ℝ)≤mass q limit p index r t read ε u at paid
  calc
    _≤5*mass q limit p index r t read ε u/(ε:ℝ) := (le_div_iff₀ ep).mpr (by nlinarith)
    _=_ := by ring

theorem certificate : NativeCertificateBounds.Bound
    (fun e => (325/(ε:ℝ))*min e.height ((out).value:ℝ))
    (NativeVariableFibers.certificate q limit p index r t read ε eps) := by
  apply NativeCertificateBounds.attach
  intro e present
  exact Classical.choose_spec (NativeVariableMetric.physical q limit p index r t read ε eps
    (NativeAtomRoot.stored cache) present)

theorem bill (u : LocalNode) :
    (u.certificate (NativeVariableFibers.certificate q limit p index r t read ε eps)).mass≤
      (325/(ε:ℝ))*mass q limit p index r t read ε u := by
  have paid := NativeCertificateBounds.subtree u (NativeVariableFibers.certificate q limit p index r t read ε eps)
    _ (certificate q limit p index r t read ε eps)
  have distributes (xs : List (NativeLocalSelected.Edge (out).piece.block.size)) :
      (xs.map (fun e => (325/(ε:ℝ))*min e.height ((out).value:ℝ))).sum=
        (325/(ε:ℝ))*(xs.map (fun e => min e.height ((out).value:ℝ))).sum := by
    induction xs with
    | nil => simp
    | cons e xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  exact paid.trans_eq (distributes _)

def route (u : LocalNode) (i j : Fin (out).piece.block.size)
    (left : number ((cache).point i)∈u.tree.leaves) (right : number ((cache).point j)∈u.tree.leaves) :
    NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) hosts i j :=
  if same : i=j then same ▸ NativeCertificateTrace.stationary i else
    NativeAtomHosts.transfer cache phase i j
      ((u.certificate (NativeVariableFibers.certificate q limit p index r t read ε eps)).route
        (u.joined (NativeAtomRoot.joined cache)) _ _ left right)

theorem diameter (u : LocalNode) (i j : Fin (out).piece.block.size)
    (left : number ((cache).point i)∈u.tree.leaves) (right : number ((cache).point j)∈u.tree.leaves) :
    (route q limit p index r t read ε eps u i j left right).cost≤
      (335/(ε:ℝ))*mass q limit p index r t read ε u := by
  by_cases same : i=j
  · subst j
    rw [route,dite_eq_left rfl,NativeCertificateTrace.stationary_cost]
    exact mul_nonneg (div_nonneg (by norm_num) ε.coe_nonneg) (nonnegative q limit p index r t read ε u)
  · rw [route,dite_eq_right same,NativeAtomHosts.cost]
    have lp := shoulder q limit p index r t read ε eps u i j left right same
    have rp := shoulder q limit p index r t read ε eps u j i right left (Ne.symm same)
    have path := (u.certificate (NativeVariableFibers.certificate q limit p index r t read ε eps)).route_cost
      (u.joined (NativeAtomRoot.joined cache)) _ _ left right
    have paid := bill q limit p index r t read ε eps u
    calc
      _≤(5/(ε:ℝ))*mass q limit p index r t read ε u+
          (325/(ε:ℝ))*mass q limit p index r t read ε u+
      (5/(ε:ℝ))*mass q limit p index r t read ε u := add_le_add (add_le_add lp (path.trans paid)) rp
      _=_ := by ring

end UndirectedSSSP.NativeSubtreeHostMetric
