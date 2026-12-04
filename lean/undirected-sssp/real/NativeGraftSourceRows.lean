import NativeGraftedNames
import NativeCallbackOrigins

/-! The original wide-state IDs in each stable callback bucket.
Keep this array beside the semantic role array so the execution forest
can retain its physical certificate origin before relocation. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftSourceRows
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedNames (Book rows destination)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

def sources (one : Book b) (j : Nat) : Array (Vertex q) :=
  let table := BusinessIndex.bucketed (destination (rank.lpack one.root.tree)) (rows one.root)
  (table.toArray[j]?.getD []).toArray.map Prod.fst

end UndirectedSSSP.NativeGraftSourceRows
