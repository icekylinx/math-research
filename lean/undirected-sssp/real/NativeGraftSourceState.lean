import NativeGraftSourceComponents
import NativeGraftSourceTable

/-! Install the original supplied physical trees at their computed
union-find representatives. The state preserves the input certificate
subtrees and the full native ownership invariant. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftSourceState
open NativeMergeHierarchy (Tree State Valid)
open NativeCertificateOrder (start)
open NativeGraftSourceComponents (tag)
variable {n : Nat} {I W : Type*}

def slots (key : Tree n I W→Fin n) : List (Tree n I W)→Vector (Option (Tree n I W)) n
  | [] => Vector.replicate n none
  | t::ts => (slots key ts).set (key t).val (some t) (key t).isLt

private theorem read (key : Tree n I W→Fin n) (ts : List (Tree n I W))
    (unique : ∀t∈ts,∀u∈ts,key t=key u → t=u) (r : Fin n) (t : Tree n I W) :
    (slots key ts).get r=some t ↔ t∈ts ∧ key t=r := by
  induction ts with
  | nil => simp [slots,Vector.get]
  | cons u ts ih =>
    change (slots key ts |>.set (key u).val (some u) (key u).isLt)[r.val]=some t ↔ _
    rw [Vector.getElem_set]
    by_cases isRoot : key u=r
    · rw [ite_eq_left (congrArg Fin.val isRoot),Option.some.injEq]
      refine ⟨fun eq => eq ▸ ⟨List.mem_cons_self,isRoot⟩,?_⟩
      rintro ⟨mem,eq⟩
      exact unique u List.mem_cons_self t mem (isRoot.trans eq.symm)
    · rw [ite_eq_right (fun eq => isRoot (Fin.ext eq))]
      change (slots key ts).get r=some t ↔ _
      rw [ih (fun a ha b hb => unique a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
      refine ⟨fun h => ⟨List.mem_cons_of_mem _ h.1,h.2⟩,?_⟩
      rintro ⟨mem,eq⟩
      exact ⟨(List.mem_cons.mp mem).resolve_left (fun same => isRoot (same ▸ eq)),eq⟩

variable (ts : List (Tree n I W))
def build : State n I W :=
  let found := NativeGraftSourceComponents.state ts
  let reps := NativeGraftSourceTable.table found
  ⟨found.uf,slots (fun t => reps.get (start t).val) ts⟩

theorem stored (clean : (ts.flatMap Tree.leaves).Nodup) (joined : ∀t∈ts,t.Joined) (r : Fin n) (t : Tree n I W) :
    (build ts).trees.get r=some t ↔ t∈ts ∧ tag ts t=r := by
  change (slots (fun u => (NativeGraftSourceTable.table (NativeGraftSourceComponents.state ts)).get (start u).val) ts).get r=some t ↔ _
  rw [NativeGraftSourceTable.exact]
  exact read (tag ts) ts (fun _ ht _ hu => NativeGraftSourceComponents.representative ts clean joined ht hu) r t

theorem valid (partition : (ts.flatMap Tree.leaves).Perm (List.finRange n)) (joined : ∀t∈ts,t.Joined) :
    Valid (build ts) := by
  have clean := partition.nodup_iff.mpr (List.nodup_finRange _)
  have root (x : Fin n) := NativeCertificateComponents.actual (NativeGraftSourceComponents.state ts)
    (NativeMergeHierarchy.build_valid _) x
  constructor
  · intro r x
    change (∃t,(build ts).trees.get r=some t ∧ x∈t.leaves) ↔ NativeCertificateRetraction.owner (NativeGraftSourceComponents.state ts) x=r
    rw [←root x]
    constructor
    · rintro ⟨t,exists_,inside⟩
      obtain ⟨held,eq⟩ := (stored ts clean joined r t).mp exists_
      exact (NativeGraftSourceComponents.contains ts t held (joined t held) inside).trans eq
    · intro eq
      obtain ⟨t,held,inside⟩ := List.mem_flatMap.mp (partition.mem_iff.mpr (List.mem_finRange x))
      exact ⟨t,(stored ts clean joined r t).mpr ⟨held,(NativeGraftSourceComponents.contains ts t held (joined t held) inside).symm.trans eq⟩,inside⟩
  · intro r t eq
    exact (List.nodup_flatMap.mp clean).1 t ((stored ts clean joined r t).mp eq).1
  · intro r t eq
    exact joined t ((stored ts clean joined r t).mp eq).1

end UndirectedSSSP.NativeGraftSourceState
