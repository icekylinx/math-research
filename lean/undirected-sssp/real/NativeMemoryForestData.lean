import NativeMarkedFiberJobs
import NativeCappedForest

/-! Source-labelled old forest data, independent of either relocation.
The shared physical preorder is carried with the same old named trees. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryJobs
open scoped NNReal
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
  sourceFactor : ℝ≥0
  sourceCount : Nat
  source : (i : Nat)→MarkTree.Site (trees i)→Fin (sourceCount+1)
  sourceOrdinal : Nat→Nat→Fin (sourceCount+1)
  sourceNumbered : ∀ i u,source i u=sourceOrdinal i (OrderedCuts.rank u)
  sourceCopies : NativeRoles.Address n→Nat→Fin (sourceCount+1)
  sourceCopied : ∀ a : NativeCopiedRows.Copy n (NativeMarkedFiberJobs.slots count names),
    sourceCopies a.role a.slot.val=
      let loc := NativeMarkedFiberJobs.location count names fallback a
      source loc.tree loc.site
  preorder : List (Fin (sourceCount+1))
  complete : preorder.Perm (List.finRange (sourceCount+1))

end UndirectedSSSP.NativeMemoryJobs
