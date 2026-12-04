import NativeRadialStarts

/-! Pack purchased maximum-row names into their own bounded integer
address space. The row-indexed inverse is materialized once. A query
reads one slot, while active price tables allocate only the packed side. -/
noncomputable section
namespace UndirectedSSSP.NativePaidSlots
variable {m : Nat}
def flags (xs : List (Fin m)) : Vector (Option (Fin m)) m :=
  let bits := MSTTreeBuilder.flagIds m xs
  Vector.ofFn (fun i => if bits.get i then some i else none)
def pack (xs : List (Fin m)) := NativeBodies.dense (flags xs)

theorem at_flag (xs : List (Fin m)) (i j : Fin m) : (flags xs).get i=some j ↔ i∈xs ∧ i=j := by
  rw [flags,show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt]
  change (if (MSTTreeBuilder.flagIds m xs).get i=true then some i else none)=some j ↔ _
  have test : (MSTTreeBuilder.flagIds m xs).get i=true ↔ i∈xs := MSTTreeBuilder.flagged _ _
  by_cases present : i∈xs
  · rw [ite_eq_left (test.mpr present)]; simp [present]
  · rw [ite_eq_right (fun h => present (test.mp h))]; simp [present]

theorem present (xs : List (Fin m)) {i : Fin m} (inside : i∈xs) :
    ∃j,(pack xs).owner.get i=some j ∧ (pack xs).roots.get j=i :=
  ((pack xs).maps i i).mp ((at_flag xs i i).mpr ⟨inside,rfl⟩)

theorem entry (xs : List (Fin m)) (j : Fin (pack xs).size) : (pack xs).roots.get j∈xs := by
  obtain ⟨i,used⟩ := (pack xs).occupied j
  have src := (at_flag xs i _).mp (((pack xs).maps i _).mpr ⟨j,used,rfl⟩)
  exact src.2 ▸ src.1

theorem size (xs : List (Fin m)) : (pack xs).size≤xs.length := by
  have result := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=xs.toFinset) (pack xs).roots.get
    (fun j _ => List.mem_toFinset.mpr (entry xs j)) (pack xs).unique.injOn
  exact (by simpa only [Finset.card_univ,Fintype.card_fin] using result : (pack xs).size≤xs.toFinset.card) |>.trans (List.toFinset_card_le _)

end UndirectedSSSP.NativePaidSlots
