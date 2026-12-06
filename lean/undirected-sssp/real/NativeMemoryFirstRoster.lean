import NativeSharedLeafOrder
import NativeMemoryForestData
import NativeRegularOrderedFrames

/-! One physical-preorder directory for the first regular relocation.
All roots share the same scatter. Each root receives exactly its own
old leaves, retaining inert anchors alongside the named real leaves. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryFirstRoster
open NativeMemoryJobs (Forest)
open NativeSharedLeafOrder (Address)
open MarkTree (Site)
variable {n : Nat} (D : Forest n)

def key (a : Address (roots:=D.count) D.trees) : Fin (D.sourceCount+1) := D.source a.1.val a.2

def build := NativeSharedLeafOrder.run D.trees (key D) D.preorder

def rows : (i : Nat)→List (Site (D.trees i)) :=
  let stored := (build D).rows
  fun i => if h : i<D.count then
    (stored.get ⟨i,h⟩).filterMap (NativeSharedLeafOrder.atRoot D.trees ⟨i,h⟩)
  else NativeOldFibers.leaves (D.trees i)

theorem finite (i : Fin D.count) : rows D i.val=NativeSharedLeafOrder.localOrder D.trees (key D) D.preorder i := by
  unfold rows
  rw [dite_eq_left i.isLt]
  change ((build D).rows.get i).filterMap _=_
  rw [show (build D).rows=NativeSharedLeafOrder.table D.trees (key D) D.preorder from NativeSharedLeafOrder.rows ..]
  rfl

theorem complete (i : Nat) : (rows D i).Perm (NativeOldFibers.leaves (D.trees i)) := by
  by_cases h : i<D.count
  · rw [show rows D i=NativeSharedLeafOrder.localOrder D.trees (key D) D.preorder ⟨i,h⟩ from finite D ⟨i,h⟩]
    exact NativeSharedLeafOrder.partition D.trees (key D) D.preorder D.complete ⟨i,h⟩
  · simp only [rows,dite_eq_right h]
    exact List.Perm.refl _

theorem present (i : Nat) (u : Site (D.trees i)) : u∈rows D i :=
  (complete D i).mem_iff.mpr (NativeOldFibers.leaves_mem u)

theorem work :
    (build D).reads=D.sourceCount+1+(NativeSharedLeafOrder.inventory (roots:=D.count) D.trees).length ∧
      (build D).writes=D.sourceCount+1+D.count+3*(NativeSharedLeafOrder.inventory (roots:=D.count) D.trees).length :=
  NativeSharedLeafOrder.work D.trees (key D) D.preorder D.complete

def order : NativeRegularOrderedFrames.Order D.trees := ⟨rows D,complete D⟩

end UndirectedSSSP.NativeMemoryFirstRoster
