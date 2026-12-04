import NativeMemoryOrdinalLookup

/-! Sound and complete reads from the shared ordinal directory, including
absent integer keys. No linear membership scan is used by the reader. -/

noncomputable section
namespace UndirectedSSSP.NativeMemoryOrdinalRead
open NativeMemoryOrdinalLookup (build lookup)

theorem hit (keys : Vector Nat n) (ordered : StrictMono keys.get) (key : Nat) (i : Fin n)
    (read : (lookup (build keys) key).1=some i) : keys.get i=key := by
  have sorted : (build keys).rows.toList.Pairwise (fun a b => a.1<b.1) := by
    simp only [build,List.toList_toArray,List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp (fun h => ordered h)
  change (NativeSortedLookup.lookup Prod.fst (build keys).rows key).1.map Prod.snd=some i at read
  rw [NativeSortedLookup.exact Prod.fst _ _ sorted] at read
  obtain ⟨pair,found,same⟩ := Option.map_eq_some_iff.mp read
  have member := List.mem_of_find?_eq_some found
  have value : pair.1=key := of_decide_eq_true
    (List.find?_some (p:=fun p : Nat×Fin n => decide (p.1=key)) found)
  obtain ⟨j,_,atJ⟩ := List.mem_map.mp
    (show pair∈(List.finRange n).map (fun j => (keys.get j,j)) from member)
  cases atJ
  change j=i at same
  subst i
  exact value

theorem missing (keys : Vector Nat n) (ordered : StrictMono keys.get) (key : Nat) :
    (lookup (build keys) key).1=none ↔ ∀i,keys.get i≠key := by
  constructor
  · intro absent i equal
    have present := NativeMemoryOrdinalLookup.found keys ordered i
    rw [equal,absent] at present
    contradiction
  · intro absent
    cases read : (lookup (build keys) key).1 with
    | none => rfl
    | some i => exact False.elim (absent i (hit keys ordered key i read))

end UndirectedSSSP.NativeMemoryOrdinalRead
