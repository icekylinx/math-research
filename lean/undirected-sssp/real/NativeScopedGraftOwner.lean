import NativeBodyPaths
import NativeGraftLowClocks
/-! Every nonempty protected interior word carries its selected soft-body
owner back to its entry. The zero-length word uses its terminal owner. -/
noncomputable section
namespace UndirectedSSSP.NativeScopedGraftOwner
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeBodyPaths (Leg Seed)
open NativeRoles (Address)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)

theorem start (j : Fin (G).bodyCount) {u : Fin q.addresses.size} {a : Address q.addresses.size}
    (path : RawRetirement.Protected (Seed u) (Leg (s:=q.source) (G) j) a) (atA : (G).owner.get a.site=some j) :
    (G).owner.get u=some j := by
  induction path with
  | @entry v h =>
    obtain rfl : v=⟨u,.entry⟩ := h
    exact atA
  | step _ row ih => exact ih (by simpa only [NativeRoles.table_read] using row.1.2)

end UndirectedSSSP.NativeScopedGraftOwner
