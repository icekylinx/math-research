import NativeSoftBodyEulerQueries
import NativeCappedFrameQuery

/-! Read the live tagged cut from the numeric root index. The result
uses the owner slot of the selected ancestor and the two ticket offsets. -/
namespace UndirectedSSSP.NativeSoftBodyFrameRead
open NativeSoftBodyEulerWords (owner name)
open NativeSoftBodyEulerQueries (Index build query)
open NativeCappedFrameQuery (compareAt word Live)
open NativeColdGeometry (View)
open NativeCutTable (Face)
open NativeCutPatches (Path)
open NativeClockLCA (offset)
open NativeFrameIndex (slot)
open NativeVirtualRosters (lca)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ}

theorem indexed (x y : Site g) : owner (lca x y)=slot x y := by
  induction g with
  | vertex => cases x;cases y;rfl
  | join l w r il ir =>
    cases x <;> cases y <;> simp only [lca,slot,owner,il,ir]

def read (idx : Index) (directory : Array Nat) (frames : Array Face) (observer target : Nat) :=
  compareAt (word directory frames) (query idx observer target).ownerSlot observer target

theorem actual (v : View A none g) (idx : NativeCutPatches.Index g) (frames : Array Face)
    (path : Path g) (live : Live frames v path 0) (target : Site g) :
    read (build g) (NativeCappedFrameOwners.build v idx) frames (offset path.site) (offset target)=some (path.cuts target) := by
  simp only [read,NativeSoftBodyEulerQueries.query_exact,name,Nat.zero_add,indexed]
  simpa only [Nat.zero_add] using NativeCappedFrameQuery.lookup _ path 0
    (NativeCappedFrameQuery.located _ frames v path 0 0 (NativeCappedFrameOwners.valid v idx) live) target

end UndirectedSSSP.NativeSoftBodyFrameRead
