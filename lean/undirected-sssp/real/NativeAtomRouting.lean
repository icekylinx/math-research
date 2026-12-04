import NativeLeafBlocks
import NativeBucketQueries

/-! Bucket each real operation once by its source atom. A target outside
that atom is left for the external compiler, never copied to other atoms. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomRouting
open NativeMergeHierarchy (State Valid Tree owns)
open NativeLeafBlocks (Compiled)
open scoped BigOperators
variable {n : Nat} {I W A : Type*} {s : State n I W}

def owner (index : Compiled s) (x : Fin n) : Fin n :=
  ((index.back.get x).map Sigma.fst).getD x

theorem owns_at (index : Compiled s) (valid : Valid s) (r x : Fin n) (owned : owns s r x) : owner index x=r := by
  obtain ⟨i,read,named⟩ := index.covers valid x
  have atI := index.named i
  rw [named] at atI
  have same : i.1=r := ((valid.cells i.1 x).mp atI).symm.trans ((valid.cells r x).mp owned)
  rw [owner,read]
  exact same

theorem inside (index : Compiled s) (valid : Valid s) (r : Fin n) (t : Tree n I W)
    (read : s.trees.get r=some t) (x : Fin n) (present : x∈t.leaves) : owner index x=r :=
  owns_at index valid r x ⟨t,read,present⟩

def batches (index : Compiled s) (source : A→Fin n) (rows : List A) :=
  BusinessIndex.bucketed (fun a => some (owner index (source a))) rows

theorem listed (index : Compiled s) (source : A→Fin n) (rows : List A) (r : Fin n) (a : A) :
    a∈(batches index source rows).get r ↔ a∈rows ∧ owner index (source a)=r := by
  simp [batches,BusinessIndex.bucketed_at]

theorem covered (index : Compiled s) (valid : Valid s) (source : A→Fin n) (rows : List A)
    (r : Fin n) (t : Tree n I W) (read : s.trees.get r=some t) (a : A) (present : a∈rows)
    (within : source a∈t.leaves) : a∈(batches index source rows).get r :=
  (listed index source rows r a).mpr ⟨present,inside index valid r t read (source a) within⟩

theorem volume (index : Compiled s) (source : A→Fin n) (rows : List A) :
    (∑r : Fin n,((batches index source rows).get r).length)=rows.length :=
  NativeBucketQueries.bucket_volume (fun a => owner index (source a)) rows

end UndirectedSSSP.NativeAtomRouting
