import NativeGraftSourceRows

/-! Keep every callback source bucket as an array in one shared
directory.  The bucket scatter and list-to-array conversion occur
before the indexed reader is returned. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftSourceDirectory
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

def table (one : Book b) : Vector (Array (Vertex q)) (rank.lpack one.root.tree) :=
  (BusinessIndex.bucketed (destination (rank.lpack one.root.tree)) (rows one.root)).map
    (fun xs => xs.toArray.map Prod.fst)

def sources (one : Book b) : Nat → Array (Vertex q) :=
  let stored := table one
  fun j => stored.toArray[j]?.getD #[]

theorem exact (one : Book b) (j : Nat) :
    sources one j=NativeGraftSourceRows.sources one j := by
  unfold sources table NativeGraftSourceRows.sources
  simp only [Vector.toArray_map,Array.getElem?_map]
  cases (BusinessIndex.bucketed (destination (rank.lpack one.root.tree)) (rows one.root)).toArray[j]? <;> simp

theorem lookup (one : Book b) (j : Fin (rank.lpack one.root.tree)) :
    sources one j=(table one).get j := by
  unfold sources
  rw [Array.getElem?_eq_getElem (by simp)]
  rfl

theorem slots (one : Book b) : (table one).toArray.size=rank.lpack one.root.tree := Vector.size_toArray _

theorem named (one : Book b) (j : Nat) :
    (sources one j).map (NativeWideDefining.role q)=(one.names.toArray[j]?.getD []).toArray := by
  rw [exact]
  unfold NativeGraftSourceRows.sources
  rw [one.stored]
  simp only [NativeGraftedNames.bins,Vector.toArray_map,Array.getElem?_map]
  cases (BusinessIndex.bucketed (destination (rank.lpack one.root.tree)) (rows one.root)).toArray[j]? <;>
    simp [Function.comp_def]

end UndirectedSSSP.NativeGraftSourceDirectory
