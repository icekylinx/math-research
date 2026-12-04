import NativeVariableCenters
import NativeVariableGates
import NativeAtomCapIndex
import NativeCapRatio

/-! The actual cap of each variable-gate atom is read from the shared
positive gate grid, is zero only for a true singleton, or is computed
from that infinite-gate atom's own finite operation and stub batch. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableCaps
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeVariableCertificates (Node)
open NativeShadowGeometry (Price)
open NativeLocalCenters (Defining Link)
open NativeShadowSeeds (seed back)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 2600000
variable (limit : Nat) (p : NativeVariableCenters.Prepared q (seed q limit) (back q limit))
    (index : NativeAtomCapIndex.Compiled q limit) (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)
local notation "piece" => NativeVariableCenters.compile q p r t read
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "ports" => (role q ∘ (piece).block.names.get)

def anchor : Vertex q := (piece).block.names.get ⟨0,(piece).block.positive⟩

theorem anchor_mem : anchor q limit p r t read∈t.leaves := by
  rw [←(piece).names]
  rw [anchor,NativeAtomBlock.get_list]
  exact List.getElem_mem _

def value (ε : ℝ≥0) : ℝ≥0 :=
  match index.gate (anchor q limit p r t read) with
  | none => NativeAtomCeilings.ceiling ε (piece).atom
  | some price => if price=0 then 0 else (ε/32)*index.bottom (anchor q limit p r t read)

theorem actual {price : ℝ≥0} (finite : index.gate (anchor q limit p r t read)=some price) :
    ShadowCompiler.price (NativeShadowSeeds.input q limit) (anchor q limit p r t read)=(price:Price) :=
  (index.actual _).symm.trans (NativeShadowForest.finite_iff.mp finite)

theorem zero (ε : ℝ≥0) (gate : index.gate (anchor q limit p r t read)=some 0) :
    value q limit p index r t read ε=0 ∧ t.leaves.length=1 := by
  refine ⟨by simp [value,gate],?_⟩
  exact NativeVariableGates.singleton q (seed q limit) (back q limit)
    (NativeVariableCenters.actual_read q p read) (anchor_mem q limit p r t read) (actual q limit p index r t read gate)

theorem positive (ε : ℝ≥0) (eps : 0<ε) (nonzero : index.gate (anchor q limit p r t read)≠some 0) :
    0<value q limit p index r t read ε := by
  unfold value
  cases finite : index.gate (anchor q limit p r t read) with
  | none => exact NativeAtomCeilings.positive ε (piece).atom
  | some price =>
    have ne : price≠0 := fun eq => nonzero (eq ▸ finite)
    dsimp only
    rw [ite_eq_right ne]
    exact mul_pos (div_pos eps (by norm_num)) (index.positive _ finite (lt_of_le_of_ne zero_le (Ne.symm ne)))

theorem stubs (ε : ℝ≥0) (f : Defining G ports 1) (present : f∈(piece).atom.stubs) :
    (ε/5)*f.cost≤13*value q limit p index r t read ε := by
  cases finite : index.gate (anchor q limit p r t read) with
  | none =>
    rw [value,finite]
    exact (NativeAtomCeilings.stub ε (piece).atom f present).le.trans (le_mul_of_one_le_left' (by norm_num))
  | some price =>
    obtain ⟨⟨e,inside⟩,_,rfl⟩ := List.mem_map.mp present
    have cheap := NativeVariableGates.below q (seed q limit) (back q limit)
      (NativeVariableCenters.actual_read q p read) (anchor_mem q limit p r t read) inside
    change (e.height:Price)<ShadowCompiler.price (NativeShadowSeeds.input q limit) (anchor q limit p r t read) at cheap
    rw [actual q limit p index r t read finite] at cheap
    have low : e.height<price := WithTop.coe_lt_coe.mp cheap
    have ne : price≠0 := fun eq => (not_lt_of_ge (zero_le : (0:ℝ≥0)≤e.height)) (eq ▸ low)
    simp only [value,finite,ite_eq_right ne]
    exact NativeCapRatio.defining ε price (index.bottom _) e.height low
      (index.rounded _ finite (lt_of_le_of_ne zero_le (Ne.symm ne))).1

theorem plan (ε : ℝ≥0) (e : Link G ports 1)
    (present : e∈(piece).atom.plan (by norm_num) ε (value q limit p index r t read ε)) :
    (ε/5)*e.cost≤13*value q limit p index r t read ε :=
  NativeAtomCeilings.plan (by norm_num) ε (value q limit p index r t read ε) 13 (piece).atom
    (by norm_num) (stubs q limit p index r t read ε) e present

end UndirectedSSSP.NativeVariableCaps
