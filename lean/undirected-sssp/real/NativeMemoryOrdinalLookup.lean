import NativeSortedLookup
import NativeMemoryJumpTable
import SSSP.Accounting

/-! A cached integer-key directory returns physical row ordinals.
The immutable array is materialized once; every later lookup performs
binary comparisons and returns its stored Fin index. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryOrdinalLookup

structure Table (n : Nat) where
  rows : Array (Nat×Fin n)

def build (keys : Vector Nat n) : Table n :=
  ⟨((List.finRange n).map (fun i => (keys.get i,i))).toArray⟩

def lookup (table : Table n) (key : Nat) : Option (Fin n)×Nat :=
  let found := NativeSortedLookup.lookup Prod.fst table.rows key
  (found.1.map Prod.snd,found.2)

theorem size (keys : Vector Nat n) : (build keys).rows.size=n := by simp [build]

theorem comparisons (table : Table n) (key : Nat) :
    (lookup table key).2≤table.rows.size.log2+2 := NativeSortedLookup.comparisons ..

theorem found (keys : Vector Nat n) (ordered : StrictMono keys.get) (i : Fin n) :
    (lookup (build keys) (keys.get i)).1=some i := by
  have sorted : (build keys).rows.toList.Pairwise (fun a b => a.1<b.1) := by
    simp only [build,List.toList_toArray,List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp (fun h => ordered h)
  have exact_ := NativeSortedLookup.exact Prod.fst (build keys).rows (keys.get i) sorted
  change (NativeSortedLookup.lookup Prod.fst (build keys).rows (keys.get i)).1.map Prod.snd=some i
  rw [exact_]
  let rows := (build keys).rows.toList
  have member : (keys.get i,i)∈rows := by simp [rows,build]
  cases hit : rows.find? (fun p => decide (p.1=keys.get i)) with
  | none =>
    have no := List.find?_eq_none.mp hit (keys.get i,i) member
    simp at no
  | some pair =>
    have at_ := List.mem_of_find?_eq_some hit
    have same : pair.1=keys.get i :=
      of_decide_eq_true (List.find?_some (p:=fun p : Nat×Fin n => decide (p.1=keys.get i)) hit)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (show pair∈(List.finRange n).map (fun j => (keys.get j,j)) from at_)
    have equal : j=i := ordered.injective same
    change some j=some i
    exact congrArg some equal

theorem work (keys : Vector Nat n) (key : Nat) :
    (lookup (build keys) key).2≤Accounting.bits n+1 := by
  have h := comparisons (build keys) key
  simpa only [size,Accounting.bits,Nat.add_assoc] using h

end UndirectedSSSP.NativeMemoryOrdinalLookup
