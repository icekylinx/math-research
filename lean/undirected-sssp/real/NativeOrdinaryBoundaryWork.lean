import NativeBucketQueries

/-! A metered pass keeps the winning row and its actual inspection count.
The left names of a complete emitted tape index pairwise distinct buckets. -/
namespace UndirectedSSSP.NativeOrdinaryBoundaryWork

def scan (f : A → B → A) (xs : List B) (st : A × Nat) : A × Nat :=
  xs.foldl (fun acc x => (f acc.1 x,acc.2+1)) st

theorem scanned (f : A → B → A) (xs : List B) (st : A × Nat) :
    scan f xs st=(xs.foldl f st.1,st.2+xs.length) := by
  induction xs generalizing st with
  | nil => simp [scan]
  | cons x xs ih =>
    change scan f xs (f st.1 x,st.2+1)=_
    rw [ih]
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem visits {k n : Nat} (key : A → Fin k) (xs : List A) (names : Vector (Fin k) (n+1))
    (pos : Fin k→Fin (n+1)) (named : ∀a,names.get (pos a)=a) (loc : ∀i,pos (names.get i)=i) :
    (∑i : Fin n,((BusinessIndex.bucketed (fun x => some (key x)) xs).get (names.get i.castSucc)).length) ≤
      xs.length := by
  let eq : Fin (n+1) ≃ Fin k := ⟨names.get,pos,loc,named⟩
  let count := fun a : Fin k => ((BusinessIndex.bucketed (fun x => some (key x)) xs).get a).length
  change (∑i : Fin n,count (eq i.castSucc))≤xs.length
  have all : (∑i : Fin (n+1),count (eq i))=xs.length :=
    (Equiv.sum_comp eq count).trans (NativeBucketQueries.bucket_volume key xs)
  rw [←all]
  let use := (Finset.univ : Finset (Fin n)).image Fin.castSucc
  have eqsum : (∑i∈use,count (eq i))=∑i : Fin n,count (eq i.castSucc) :=
    Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)
  rw [←eqsum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end UndirectedSSSP.NativeOrdinaryBoundaryWork
