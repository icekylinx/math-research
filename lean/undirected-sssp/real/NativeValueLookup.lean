import NativeBodyMemory
import DyadicTable

/-! Keep integer site names in a measured, sorted local dictionary.
A binary predecessor on materialized entries recovers an exact name for
any value known to occur, including repeated values at different sites. -/
namespace UndirectedSSSP.NativeValueLookup
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)
variable {A W : Type*} [LinearOrder W]

def build (key : A → W) (xs : List A) : Array A × Nat :=
  let r := sort (fun x y => decide (key x≤key y)) xs
  (r.1.toArray,r.2)

theorem perm (key : A → W) (xs : List A) : (build key xs).1.toList.Perm xs := by
  simpa only [build,sort_correct,List.toList_toArray] using List.mergeSort_perm xs (fun x y => decide (key x≤key y))

theorem sorted (key : A → W) (xs : List A) : (build key xs).1.toList.Pairwise (fun x y => key x≤key y) := by
  let cmp := fun x y => decide (key x≤key y)
  have trans (a b c : A) (ab : cmp a b=true) (bc : cmp b c=true) : cmp a c=true :=
    decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc))
  have total (a b : A) : (cmp a b || cmp b a)=true := by simpa [cmp] using le_total (key a) (key b)
  simpa only [build,cmp,sort_correct,List.toList_toArray,decide_eq_true_eq] using List.pairwise_mergeSort trans total xs

theorem sort_work (key : A → W) (xs : List A) (h : Nat) (fits : xs.length≤2^h) :
    (build key xs).2≤xs.length*h := sort_comparisons _ _ _ fits

def read (key : A → W) (xs : Array A) (fallback : A) (want : W) : Option A × Nat :=
  let result := DyadicTable.predecessor (fun i => key (xs[i]?.getD fallback)) want 0 (xs.size-1)
  (xs[result.1]?,result.2)

theorem found (key : A → W) (xs : Array A) (fallback : A) (want : W)
    (ordered : xs.toList.Pairwise (fun x y => key x≤key y)) (supplied : ∃x∈xs,key x=want) :
    ∃a,(read key xs fallback want).1=some a ∧ a∈xs ∧ key a=want := by
  obtain ⟨x,listed,eq⟩ := supplied
  obtain ⟨j,fit,hx⟩ := Array.mem_iff_getElem.mp listed
  let price := fun i : Nat => key (xs[i]?.getD fallback)
  let position := (DyadicTable.predecessor price want 0 (xs.size-1)).1
  have atI (i : Nat) (fit : i<xs.size) : price i=key xs[i] := by simp only [price,Array.getElem?_eq_getElem fit,Option.getD_some]
  have less {r t : Nat} (ht : t<xs.size) (le : r≤t) : price r≤price t := by
    by_cases same : r=t
    · rw [same]
    · have left : r<xs.size := by omega
      rw [atI r left,atI t ht]
      have h := List.pairwise_iff_getElem.mp ordered r t (by simpa using left) (by simpa using ht) (by omega)
      change key xs.toList[r] ≤ key xs.toList[t] at h
      simpa using h
  have located : price j=want := (atI j fit).trans ((congrArg key hx).trans eq)
  obtain ⟨_,last,lower,next⟩ := DyadicTable.predecessor_spec price want 0 (xs.size-1) ((less fit (Nat.zero_le j)).trans_eq located)
  change position≤0+(xs.size-1) at last
  change price position≤want at lower
  change position=0+(xs.size-1) ∨ want<price (position+1) at next
  have within : position<xs.size := by omega
  have above : j≤position := by
    by_contra! bad
    rcases next with endAt|small
    · omega
    · exact small.not_ge ((less fit (by omega)).trans_eq located)
  exact ⟨xs[position],Array.getElem?_eq_getElem within,Array.getElem_mem within,(atI position within).symm.trans (lower.antisymm ((less within above).trans_eq' located))⟩

theorem read_work (key : A → W) (xs : Array A) (fallback : A) (want : W) :
    (read key xs fallback want).2≤DyadicTable.bits (xs.size-1) := DyadicTable.comparisons _ _ _ _

end UndirectedSSSP.NativeValueLookup
