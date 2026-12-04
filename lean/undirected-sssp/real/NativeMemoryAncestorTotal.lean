import NativeMemoryAncestorSearch
import SSSP.Accounting

/-! Completeness of the shared ancestor query for a preorder-numbered
parent array. A root points to itself; every other parent has lower index.
The array length supplies the search depth without any external cap. -/

namespace UndirectedSSSP.NativeMemoryAncestorTotal
open NativeMemoryJumpTable (Row Built)
variable {n : Nat}

theorem stable (parent : Row n) (before : ∀x,(parent.get x).val≤x.val) (k : Nat) (x : Fin n)
    (within : x.val≤k) : parent.get (parent.get^[k] x)=parent.get^[k] x := by
  induction k generalizing x with
  | zero =>
    change parent.get x=x
    apply Fin.ext
    have bound := before x
    omega
  | succ k ih =>
    by_cases fixed : parent.get x=x
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      apply ih
      have bound := before x
      have different : (parent.get x).val≠x.val := fun eq => fixed (Fin.ext eq)
      omega

theorem stays {X : Type*} (next : X→X) (x : X) {k j : Nat}
    (fixed : next (next^[k] x)=next^[k] x) (later : k≤j) : next^[j] x=next^[k] x := by
  calc
    _ = next^[j-k] (next^[k] x) := by rw [←Function.iterate_add_apply,Nat.sub_add_cancel later]
    _ = _ := Function.iterate_fixed fixed (j-k)

def query (parent : Row n) (table : Built n) (test : Fin n→Bool) (x : Fin n) : Fin n×Nat :=
  NativeMemoryAncestorSearch.scan (NativeMemoryJumpTable.jump parent table) test (Accounting.bits n) x

theorem comparisons (parent : Row n) (table : Built n) (test : Fin n→Bool) (x : Fin n) :
    (query parent table test x).2=Accounting.bits n := NativeMemoryAncestorSearch.comparisons ..

theorem complete (parent : Row n) (before : ∀x,(parent.get x).val≤x.val)
    (test : Fin n→Bool) (down : ∀x,test (parent.get x)=true → test x=true)
    (x : Fin n) (live : test x=true) :
    let result := query parent (NativeMemoryJumpTable.build parent (Accounting.bits n)) test x
    (∃a,result.1=parent.get^[a] x) ∧ test result.1=true ∧
      ∀j,test (parent.get^[j] x)=true → ∃d,result.1=parent.get^[d] (parent.get^[j] x) := by
  intro result
  have indexed := NativeMemoryJumpTable.indexed parent (Accounting.bits n)
  obtain ⟨a,range,found,paid,best⟩ := NativeMemoryAncestorSearch.highest parent.get
    (NativeMemoryJumpTable.jump parent (NativeMemoryJumpTable.build parent (Accounting.bits n)))
    test down (Accounting.bits n) indexed x live
  change result.1=parent.get^[a] x at found
  refine ⟨⟨a,found⟩,found ▸ paid,?_⟩
  intro j yes
  by_cases inside : j<2^Accounting.bits n
  · have order := best j inside yes
    exact ⟨a-j,found.trans (by rw [←Function.iterate_add_apply,Nat.sub_add_cancel order])⟩
  · have limit : n<2^Accounting.bits n := Nat.lt_log2_self
    have fixed := stable parent before n x x.isLt.le
    have after : parent.get^[j] x=parent.get^[n] x := stays parent.get x fixed (by omega)
    have accepted : test (parent.get^[n] x)=true := after ▸ yes
    have chosen := best n limit accepted
    have same : parent.get^[a] x=parent.get^[n] x := stays parent.get x fixed chosen
    exact ⟨0,found.trans (same.trans after.symm)⟩

end UndirectedSSSP.NativeMemoryAncestorTotal
