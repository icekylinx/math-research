import NativeSubatomProgram
import NativeOrdinaryAddresses
import CompleteNativeGrid

/-! In a base subatom the sorted physical MST itself supplies the root
lookup, the unique native address of every local vertex and positive widths.
The parent cap is applied to each stored join without sorting raw edges. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeBaseRoot
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link State query)
open NativeOrdinaryAddresses (mark)
variable {n m : Nat} (es : Edges n m) (s : Fin n)
set_option quotPrecheck false
local notation "st" => (NativeSubatomProgram.base es).state

theorem history : NativeMergeHierarchy.History st (NativeLocalBase.order es).1.reverse := by
  have h := NativeMergeObserver.history (NativeMergeHierarchy.initial n) [] (NativeMergeHierarchy.initial_history n)
    (NativeSubatomProgram.baseEvents es) (by simpa using NativeLocalBase.ordered es) (by simp)
  simpa only [NativeSubatomProgram.base,NativeSubatomProgram.links,List.append_nil] using h

def root := ((st).trees.get (query st s).2.1).getD (.leaf s)

theorem stored : (st).trees.get (query st s).2.1=some (root es s) := by
  obtain ⟨tree,read,_⟩ := NativeMergeHierarchy.query_owns st (history es).valid s
  simp [root,read]

private theorem walk (conn : Connected (OriginalLocal.tagged es)) (x y : Fin n) :
    Bottleneck.Path (fun u v => ∃id,LocalArms.Uses es u id v ∧ True) x y := by
  let g := OriginalLocal.tagged es
  have route := HandledPrimMST.spanning g conn x y
  induction route with
  | nil => exact .nil _
  | cons hop _ ih =>
    obtain ⟨⟨i,back⟩,_,left,right⟩ := hop
    refine .cons ⟨i,⟨_,rfl,rfl,?_⟩,trivial⟩ ih
    cases back
    · exact .inl ⟨left,right⟩
    · exact .inr ⟨right,left⟩

theorem all (conn : Connected (OriginalLocal.tagged es)) : (root es s).leaves.Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup ((history es).valid.unique _ _ (stored es s)) (List.nodup_finRange _)).mpr
  intro x
  refine ⟨fun _ => List.mem_finRange _,fun _ => ?_⟩
  obtain ⟨r,t,read,cut⟩ := (NativeSubatomProgram.base_cut es (fun _ => True) (fun _ _ => trivial) s x).mpr (walk es conn s x)
  obtain ⟨src,dst⟩ := t.cut_inside _ cut
  have eq : (query st s).2.1=r := ((history es).valid.cells r s).mp ⟨t,read,src⟩
  rw [←eq,stored] at read
  exact (Option.some.inj read).symm ▸ dst

def clip (q : ℝ) : Tree n Nat ℝ → Tree n Unit ℝ
  | .leaf x => .leaf x
  | .join l e r => .join (clip q l) ⟨e.tail,e.head,(),min q e.height⟩ (clip q r)

theorem leaves (q : ℝ) (t : Tree n Nat ℝ) : (clip q t).leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | join l e r il ir => exact congrArg₂ List.append il ir

def tree (q : ℝ) := clip q (root es s)

theorem complete (conn : Connected (OriginalLocal.tagged es)) (q : ℝ) :
    (tree es s q).leaves.Perm (List.finRange n) := by rw [tree,leaves];exact all es s conn

private theorem units (q : ℝ) (qp : 0<q) (t : Tree n Nat ℝ) (pos : ∀e∈t.links,0<e.height) :
    CompleteNativeGrid.PositiveWidths ((clip q t).erase mark) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨lt_min qp (pos e List.mem_cons_self),
      il (fun a hit => pos a (List.mem_cons_of_mem _ (List.mem_append_left _ hit))),
      ir (fun a hit => pos a (List.mem_cons_of_mem _ (List.mem_append_right _ hit)))⟩

theorem widths (positive : ∀i,0<(es.get i).weight) (q : ℝ) (qp : 0<q) :
    CompleteNativeGrid.PositiveWidths ((tree es s q).erase mark) := by
  apply units q qp
  intro e hit
  have keep := List.mem_reverse.mp ((history es).origin _ _ (stored es s) e hit)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((NativeLocalBase.perm es).mem_iff.mp keep)
  exact_mod_cast positive i

end UndirectedSSSP.NativeLargeBaseRoot
