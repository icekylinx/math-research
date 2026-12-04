import IndexedAffordablePlacement

/-! Exact integer-key lookup in a cached sorted array. The measured query
uses binary threshold search followed by one equality test. -/

noncomputable section
namespace UndirectedSSSP.NativeSortedLookup

theorem find_exact {X : Type*} (key : X → Nat) (needle : Nat) (xs : List X)
    (sorted : xs.Pairwise (fun x y => key x<key y)) :
    (xs.find? (fun x => decide (needle≤key x))).filter (fun x => decide (key x=needle))=
      xs.find? (fun x => decide (key x=needle)) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sorted
    by_cases before : needle≤key x
    · simp only [List.find?_cons,decide_eq_true before]
      by_cases same : key x=needle
      · simp [same]
      · have missing : tail.find? (fun y => decide (key y=needle))=none := by
          apply List.find?_eq_none.mpr
          intro y hy
          have order := first y hy
          simp only [decide_eq_true_eq]
          omega
        simp [same,missing]
    · have different : key x≠needle := by omega
      simpa [List.find?_cons,before,different] using ih later

def lookup {X : Type*} (key : X → Nat) (rows : Array X) (needle : Nat) : Option X × Nat :=
  let next := IndexedAffordablePlacement.searchArray rows (fun x => decide (needle≤key x))
  (next.1.filter (fun x => decide (key x=needle)),next.2+1)

theorem exact {X : Type*} (key : X → Nat) (rows : Array X) (needle : Nat)
    (sorted : rows.toList.Pairwise (fun x y => key x<key y)) :
    (lookup key rows needle).1=rows.toList.find? (fun x => decide (key x=needle)) := by
  unfold lookup
  dsimp only
  rw [IndexedAffordablePlacement.searchArray_exact]
  · exact find_exact key needle rows.toList sorted
  · apply sorted.imp
    intro x y lt hx
    exact decide_eq_true ((of_decide_eq_true hx).trans lt.le)

theorem comparisons {X : Type*} (key : X → Nat) (rows : Array X) (needle : Nat) :
    (lookup key rows needle).2≤rows.size.log2+2 := by
  have h := IndexedAffordablePlacement.searchArray_comparisons rows (fun x => decide (needle≤key x))
  change (IndexedAffordablePlacement.searchArray rows _).2+1≤_
  omega

end UndirectedSSSP.NativeSortedLookup
