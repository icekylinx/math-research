import NativeFinishResult
import Mathlib.Data.List.FinRange

/-! The physical finish table is an explicit bijection between roster
slots and output positions. This gives the original catalog descriptors
in exactly the same order as the installed neighbors and their charges. -/

noncomputable section
namespace UndirectedSSSP.NativeFinishRoster
open scoped NNReal
open OriginalOutput (Graph)
open NativeClockGaps (Anchors)
open NativeFinishResult (Result)
variable {n d : Nat} {V J A : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors (Fin n) V}
  {home : Fin d→Fin n→Prop} {arc : Fin d→Fin d→Prop} {S Q : ℝ} {fee : Fin d→ℝ}
variable (out : Result G pts d home arc S Q fee)

def child (p : Fin (d-1+1)) := (out.order.get p).1

theorem injective : Function.Injective (child out) := by
  intro i j h
  apply Fin.ext
  exact (out.ordinal i).symm.trans ((congrArg out.rank.get h).trans (out.ordinal j))

theorem all (positive : 0<d) : Function.Surjective (child out) := by
  apply ((Fintype.bijective_iff_injective_and_card (child out)).mpr ⟨injective out,?_⟩).surjective
  simp only [Fintype.card_fin]
  omega

theorem rank_bound (positive : 0<d) (i : Fin d) : out.rank.get i<d := by
  obtain ⟨j,rfl⟩ := all out positive i
  rw [child,out.ordinal]
  have h:=j.isLt
  omega

def children (roster : Vector A d) := out.order.toList.map (fun row => roster.get row.1)

theorem at_position (roster : Vector A d) (p : Fin (d-1+1)) :
    (children out roster)[p.val]'(by simpa only [children,List.length_map,Vector.length_toList] using p.isLt)=roster.get (child out p) := by
  simp [children,child,Vector.get]

theorem perm (positive : 0<d) (roster : Vector A d) : (children out roster).Perm roster.toList := by
  have ids : (List.ofFn (child out)).Perm (List.finRange d) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective (injective out)) (List.nodup_finRange d)).mpr
    intro i
    simp only [List.mem_ofFn,List.mem_finRange,iff_true]
    exact all out positive i
  have h := ids.map roster.get
  have origins : (List.finRange d).map roster.get=roster.toList := by
    rw [←List.ofFn_eq_map]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Vector.get]
  rw [origins] at h
  have view : (List.ofFn (child out)).map roster.get=children out roster := by
    apply List.ext_getElem
    · simp [children]
    · intro i hi hj
      simp only [children,List.getElem_map,List.getElem_ofFn,Vector.getElem_toList,child]
      rfl
  rwa [view] at h

theorem edge (before after : Fin (d-1+1))
    (retained : arc (child out before) (child out after)) : before<after := by
  have increasing := out.forward _ _ retained
  change before.val<after.val
  simpa only [child,out.ordinal] using increasing

end UndirectedSSSP.NativeFinishRoster
