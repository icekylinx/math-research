import NativeVariableAtoms
import NativeShadowSweep

/-! The executed variable-gate pass stores both gate sweeps and all
vertex prices before filtering any selected edge. Reference predicates
are used only in the equality proof. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableRun
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideRows (edges mesh macroRow)
open NativeWideDefining (Vertex)
open NativeShadowGeometry (Price blocks input)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 1600000
local notation "N" => q.addresses.size
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
variable (front back : Vector Price (blocks q))

def gates : Vector Price (4*(8*N)) :=
  let data := input q front back
  let values := NativeShadowSweep.execute data
  let positions := data.position
  let radii := data.radius
  Vector.ofFn (fun x => max (max (values.1.get (positions x)) (values.2.get (positions x).rev)) (radii x))

theorem gates_at (x : Vertex q) :
    (gates q front back).get x=ShadowCompiler.price (input q front back) x := by
  rw [show (gates q front back).get x=_ from Vector.getElem_ofFn x.isLt]
  rw [NativeShadowSweep.execute_exact]
  rfl

def retained :=
  let values := gates q front back
  let selected := (NativeWideMerge.order E M mac).1
  selected.filter (fun e => decide ((e.height:Price)<values.get e.tail))

theorem retained_exact : retained q front back=NativeVariableAtoms.retained q front back := by
  unfold retained NativeVariableAtoms.retained
  apply List.filter_congr
  intro e _
  rw [gates_at]

def build := NativeMergeHierarchy.build (retained q front back)

theorem exact : build q front back=NativeVariableAtoms.state q front back :=
  congrArg NativeMergeHierarchy.build (retained_exact q front back)

theorem valid : NativeMergeHierarchy.Valid (build q front back) := NativeMergeHierarchy.build_valid _

end UndirectedSSSP.NativeVariableRun
