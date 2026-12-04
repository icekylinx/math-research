import NativeSoftBodyHeavyRows

/-! A retained node's postorder mass counts only sparse roster nodes.
Summing the subtree recurrences over a preorder suffix cancels all
interior edges. Each child belongs to a single parent bucket. -/
namespace UndirectedSSSP.NativeSoftBodyHeavyMass
open NativeSoftBodyHeavyRows (Info children child_iff summarize)
variable (parent : Vector (Fin n) n)
private theorem distinct (xs : List (Fin n)) (uniq : xs.Nodup) :
    (xs.flatMap (children parent).get).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    rw [children,BusinessIndex.bucketed_at]
    exact (List.nodup_finRange n).filter _
  · apply uniq.imp
    intro x y distinct z a b
    exact distinct (((child_iff parent x z).mp a).1.symm.trans ((child_iff parent y z).mp b).1)

private theorem sum_of_children (mass : Fin n→Nat)
    (equation : ∀x,mass x=(((children parent).get x).map mass).sum+1) (xs : List (Fin n)) :
    (xs.map mass).sum=((xs.flatMap (children parent).get).map mass).sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,List.length_cons]
    rw [equation x,ih];omega

theorem bounded (topology : ∀x,parent.get x≤x) (mass : Fin n→Nat)
    (equation : ∀x,mass x=(((children parent).get x).map mass).sum+1) (x : Fin n) : mass x≤n := by
  let tail := (List.finRange n).filter (fun j => decide (x<j))
  let suffix := x::tail
  have all : suffix.Nodup := List.nodup_cons.mpr
    ⟨fun h => (lt_irrefl x) (of_decide_eq_true (List.mem_filter.mp h).2),(List.nodup_finRange _).filter _⟩
  have below : suffix.flatMap (children parent).get ⊆ tail := by
    intro y mem
    obtain ⟨p,in_,edge⟩ := List.mem_flatMap.mp mem
    obtain ⟨home,ne⟩ := (child_iff parent p y).mp edge
    have lt : p<y := lt_of_le_of_ne (home ▸ topology y) ne.symm
    have after : x≤p := (List.mem_cons.mp in_).elim (fun eq => eq ▸ le_rfl)
      (fun later => (of_decide_eq_true (List.mem_filter.mp later).2).le)
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (after.trans_lt lt)⟩
  obtain ⟨z,perm,sub⟩ := List.subperm_of_subset (distinct parent suffix all) below
  have included := (sub.map mass).sum_le_sum (fun _ _ => Nat.zero_le _)
  have same := (perm.map mass).sum_eq
  have balance := sum_of_children parent mass equation suffix
  change mass x+(tail.map mass).sum=((suffix.flatMap (children parent).get).map mass).sum+suffix.length at balance
  have cap : suffix.length≤n := by simpa only [Fintype.card_fin] using all.length_le_card
  omega

open AffordablePlacement (Container)
open NativeVirtualParents (Times assemble)
variable {g : MarkTree.Tree ℝ} (times : Times g) (sites : List (Container g))

theorem actual (x : Fin (assemble times sites).parents.rows.length) :
    let tab := NativeSoftBodyHeavyRows.build times sites
    0<(tab.get x).mass ∧ (tab.get x).mass≤(assemble times sites).parents.rows.length := by
  let tab := NativeSoftBodyHeavyRows.build times sites
  let par := (NativeMemoryAssemblyIndex.build times sites).pointers
  have eq (y) : (tab.get y).mass=(((children par).get y).map (fun i => (tab.get i).mass)).sum+1 :=
    (congrArg Info.mass (NativeSoftBodyHeavyRows.actual times sites y).1).trans (NativeSoftBodyHeavyRows.sum ..)
  exact ⟨by rw [eq x];omega,bounded par (NativeMemoryAssemblyIndex.before times sites) _ eq x⟩

end UndirectedSSSP.NativeSoftBodyHeavyMass
