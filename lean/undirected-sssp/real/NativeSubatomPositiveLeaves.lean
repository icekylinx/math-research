import NativeSubatomPositiveProjection

/-! Each collapsed zero region keeps every source leaf's class at its
unique attachment. Thus every surviving positive link joins its two
actual descendant branches after changing endpoints to zero classes. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPositiveLeaves
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeSubatomPositiveProjection (metric build)
open NativeSubatomIsolatedReplay (priced)
variable {n k : Nat} {I : Type*} (group : Fin n→Fin k) (level len : Link n I Nat→ℝ≥0)

theorem constant (t : Tree n I Nat) (joined : t.Joined) (flat : ∀e∈t.links,group e.tail=group e.head)
    (x y : Fin n) (one : x∈t.leaves) (two : y∈t.leaves) : group x=group y := by
  induction t generalizing x y with
  | leaf a => exact congrArg group ((List.mem_singleton.mp one).trans (List.mem_singleton.mp two).symm)
  | join l e r il ir =>
    have left := il joined.2.2.1 (fun a h => flat a (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have right := ir joined.2.2.2 (fun a h => flat a (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    have mid := flat e List.mem_cons_self
    rcases List.mem_append.mp one with xl|xr <;> rcases List.mem_append.mp two with yl|yr
    · exact left x y xl yl
    · exact (left x _ xl joined.1).trans (mid.trans (right _ y joined.2.1 yr))
    · exact (right x _ xr joined.2.1).trans (mid.symm.trans (left _ y joined.1 yl))
    · exact right x y xr yr

theorem projection (t : Tree n I Nat) (joined : t.Joined) (order : (priced level t).Ordered)
    (free : ∀e∈t.links,level e=0 → group e.tail=group e.head) :
    (∀x∈t.leaves,group x∈(metric group level len t).leaves) ∧ (metric group level len t).Joined := by
  induction t with
  | leaf a => exact ⟨fun x h => List.mem_singleton.mp h ▸ List.mem_singleton_self _,trivial⟩
  | join l e r il ir =>
    rw [metric]
    split
    · obtain ⟨ls,lj⟩ := il joined.2.2.1 order.1 (fun a h => free a (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      obtain ⟨rs,rj⟩ := ir joined.2.2.2 order.2.1 (fun a h => free a (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      refine ⟨?_,ls _ joined.1,rs _ joined.2.1,lj,rj⟩
      intro x h
      exact (List.mem_append.mp h).elim (fun inL => List.mem_append_left _ (ls x inL)) (fun inR => List.mem_append_right _ (rs x inR))
    · rename_i no
      have z := nonpos_iff_eq_zero.mp (not_lt.mp no)
      have flat (a : Link n I Nat) (h : a∈(Tree.join l e r).links) : group a.tail=group a.head := by
        apply free a h
        rcases List.mem_cons.mp h with rfl|sub
        · exact z
        · apply nonpos_iff_eq_zero.mp
          apply LE.le.trans_eq _ z
          apply order.2.2 ⟨a.tail,a.head,a.id,level a⟩
          rw [NativeSubatomIsolatedReplay.links,NativeSubatomIsolatedReplay.links,←List.map_append]
          exact List.mem_map.mpr ⟨a,sub,rfl⟩
      exact ⟨fun x h => List.mem_singleton.mpr (constant group _ joined flat x e.tail h (List.mem_append_left _ joined.1)),trivial⟩

theorem count (t : Tree n I Nat) : (metric group level len t).links.length≤t.links.length := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    rw [metric]
    split
    · simp only [Tree.links,List.length_cons,List.length_append]
      omega
    · exact Nat.zero_le _

open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomPhysicalForest (Branch forest source)
open NativeSubatomZeroNames (cell)
variable {m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)

theorem actual (t : Branch es conn s j) (used : t∈forest es conn s j) :
    (∀x∈t.leaves,cell es conn s j x∈(build es conn s j t).leaves) ∧ (build es conn s j t).Joined := by
  rw [NativeSubatomPositiveProjection.actual]
  apply projection _ _ _ t (NativeSubatomPhysicalForest.joined es conn s j t used) (NativeSubatomPricedForest.ordered es conn s j t used)
  intro e mem cheap
  obtain ⟨l,r,_⟩ := NativeSubatomPhysicalForest.known es conn s j used mem
  rw [l,r]
  exact NativeSubatomZeroNames.pair es conn s j e.id cheap

end UndirectedSSSP.NativeSubatomPositiveLeaves
