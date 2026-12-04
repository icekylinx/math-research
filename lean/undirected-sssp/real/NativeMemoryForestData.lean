import NativeMarkedFiberJobs
import NativeCappedForest

/-! Source-labelled old forest data, independent of either relocation.
The shared physical preorder is carried with the same old named trees. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryJobs
open NativeCappedForest (ClockTree)
open NativeMarkedFiberJobs (Anchors)
open OrderedCuts (Location Hierarchy)
open CompleteNativeGrid (PositiveWidths)

structure Forest (n : Nat) where
  count : Nat
  trees : Nat → ClockTree
  names : Anchors n trees
  fallback : Location trees
  shapes : ∀ i : Fin count, Hierarchy (trees i.val)
  positive : ∀ i : Fin count, PositiveWidths (trees i.val)
  sourceLimit : Nat
  sourceCount : Nat
  source : (i : Nat)→MarkTree.Site (trees i)→Fin (sourceCount+1)
  preorder : List (Fin (sourceCount+1))
  complete : preorder.Perm (List.finRange (sourceCount+1))

end UndirectedSSSP.NativeMemoryJobs
