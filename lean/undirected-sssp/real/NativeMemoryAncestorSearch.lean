import NativeMemoryJumpTable

/-! Measured highest-affordable ancestor search on shared doubling rows.
The result is the last accepted ancestor in the searched finite prefix. -/

namespace UndirectedSSSP.NativeMemoryAncestorSearch
variable {X : Type*}

def scan (jump : Nat→X→X) (test : X→Bool) : Nat→X→X×Nat
  | 0,x => (x,0)
  | k+1,x =>
    let y := jump k x
    let rest := scan jump test k (if test y then y else x)
    (rest.1,rest.2+1)

theorem comparisons (jump : Nat→X→X) (test : X→Bool) (k : Nat) (x : X) :
    (scan jump test k x).2=k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [scan,ih]

theorem back (next : X→X) (test : X→Bool)
    (down : ∀x,test (next x)=true → test x=true) (k : Nat) (x : X)
    (yes : test (next^[k] x)=true) : test x=true := by
  induction k generalizing x with
  | zero => exact yes
  | succ k ih =>
    rw [Function.iterate_succ_apply] at yes
    exact down x (ih (next x) yes)

theorem earlier (next : X→X) (test : X→Bool)
    (down : ∀x,test (next x)=true → test x=true) (x : X) {i j : Nat} (order : i≤j)
    (yes : test (next^[j] x)=true) : test (next^[i] x)=true := by
  apply back next test down (j-i) (next^[i] x)
  rw [←Function.iterate_add_apply, Nat.sub_add_cancel order]
  exact yes

theorem highest (next : X→X) (jump : Nat→X→X) (test : X→Bool)
    (down : ∀x,test (next x)=true → test x=true) (k : Nat)
    (table : ∀j<k,∀x,jump j x=next^[2^j] x) (x : X) (valid : test x=true) :
    ∃a,a<2^k ∧ (scan jump test k x).1=next^[a] x ∧ test (next^[a] x)=true ∧
      ∀j<2^k,test (next^[j] x)=true → j≤a := by
  induction k generalizing x with
  | zero => exact ⟨0,by decide,rfl,valid,fun j hj _ => by simpa using hj⟩
  | succ k ih =>
    have lower : ∀j<k,∀x,jump j x=next^[2^j] x := fun j hj => table j (by omega)
    have atJump := table k (by omega) x
    by_cases hit : test (next^[2^k] x)=true
    · obtain ⟨a,small,found,paid,best⟩ := ih lower (next^[2^k] x) hit
      have same : next^[a] (next^[2^k] x)=next^[2^k+a] x := by
        rw [←Function.iterate_add_apply,Nat.add_comm]
      refine ⟨2^k+a,by rw [Nat.pow_succ];omega,?_,same ▸ paid,?_⟩
      · simpa only [scan,atJump,hit,ite_true] using found.trans same
      · intro j hj yes
        by_cases before : j<2^k
        · omega
        · have offset : j-2^k<2^k := by rw [Nat.pow_succ] at hj;omega
          have yes' : test (next^[j-2^k] (next^[2^k] x))=true := by
            rw [←Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
            exact yes
          have bound := best (j-2^k) offset yes'
          omega
    · obtain ⟨a,small,found,paid,best⟩ := ih lower x valid
      refine ⟨a,by rw [Nat.pow_succ];omega,?_,paid,?_⟩
      · simpa [scan,atJump,hit] using found
      · intro j hj yes
        have before : j<2^k := by
          by_contra no
          exact hit (earlier next test down x (by omega) yes)
        exact best j before yes

end UndirectedSSSP.NativeMemoryAncestorSearch
