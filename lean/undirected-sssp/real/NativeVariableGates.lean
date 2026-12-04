import NativeVariableCertificates
import NativeAtomAssembly

/-! A materialized variable-gate atom has one common actual gate.
Zero-gate atoms are genuine singletons, with no positive physical joins. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableGates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeVariableCertificates (Node)
open NativeShadowGeometry (Price blocks input)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
variable (front back : Vector Price (blocks q))
local notation "state" => NativeVariableAtoms.state q front back
local notation "gate" => ShadowCompiler.price (input q front back)

theorem common {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    {x y : Vertex q} (left : x∈t.leaves) (right : y∈t.leaves) : gate x=gate y := by
  have joined := (NativeMergeHierarchy.build_valid (NativeVariableAtoms.retained q front back)).joined r t read
  have along {u v : Vertex q} (path : Path (NativeDefiningAtoms.Arc t) u v) : gate u=gate v := by
    induction path with
    | nil => rfl
    | cons one _ ih =>
      obtain ⟨e,present,ways⟩ := one
      have same := NativeVariableCertificates.gate_equal q front back read present
      exact (ways.elim (fun ⟨l,h⟩ => l ▸ h ▸ same) (fun ⟨l,h⟩ => l ▸ h ▸ same.symm)).trans ih
  exact along (NativeDefiningAtoms.connected t joined left right)

theorem below {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    {x : Vertex q} (leaf : x∈t.leaves) {e : NativeVariableCertificates.Edge q} (inside : e∈t.links) :
    (e.height:Price)<gate x := by
  have joined := (NativeMergeHierarchy.build_valid (NativeVariableAtoms.retained q front back)).joined r t read
  have tail := (NativeAtomAssembly.endpoints t joined e inside).1
  rw [←common q front back read tail leaf]
  exact NativeVariableCertificates.cheap q front back read inside

theorem singleton {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    {x : Vertex q} (leaf : x∈t.leaves) (zero : gate x=0) : t.leaves.length=1 := by
  cases t with
  | leaf => rfl
  | join l e u =>
    have low := below q front back read leaf (List.mem_cons_self (a:=e))
    rw [zero] at low
    exact (not_lt_of_ge (bot_le : (0:Price)≤e.height)) low |>.elim

end UndirectedSSSP.NativeVariableGates
