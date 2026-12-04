import NativeIntegerBuckets

/-! A shared array of starts for a bank of variable-length rows. The
flattened address is the row start plus a local integer offset. Both
the terminal start and starts of empty rows are stored. -/
namespace UndirectedSSSP.NativeRaggedOffsets

variable {A : Type*}

def starts (xs : List (List A)) : Array Nat :=
  (xs.scanl (fun old row => old+row.length) 0).toArray

def atRow (xs : List (List A)) (i : Nat) := ((starts xs)[i]?).getD 0

private theorem fold_size (xs : List (List A)) (z : Nat) :
    xs.foldl (fun s row => s+row.length) z=z+xs.flatten.length := by
  induction xs generalizing z with
  | nil => simp
  | cons a as ih => simp [ih,Nat.add_assoc]

theorem at_eq (xs : List (List A)) {i : Nat} (fit : i≤xs.length) :
    atRow xs i=(xs.take i).flatten.length := by
  have h : i<(xs.scanl (fun z row => z+row.length) 0).length := by simpa only [List.length_scanl] using Nat.lt_succ_of_le fit
  unfold atRow starts
  rw [List.getElem?_toArray,List.getElem?_eq_getElem h,Option.getD_some,List.getElem_scanl,fold_size,Nat.zero_add]

theorem read (xs : List (List A)) {i j : Nat} {row : List A} {a : A}
    (part : xs[i]?=some row) (inRow : row[j]?=some a) :
    xs.flatten[atRow xs i+j]?=some a := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp part
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp inRow
  have split : xs.take i ++ (row :: xs.drop (i+1))=xs := by
    rw [←eq,List.getElem_cons_drop,List.take_append_drop]
  rw [at_eq xs hi.le]
  conv_lhs => lhs; rw [←split,List.flatten_append,List.flatten_cons]
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_append_left hj,inRow]

theorem size (xs : List (List A)) : (starts xs).size=xs.length+1 := by simp [starts,List.length_scanl]

end UndirectedSSSP.NativeRaggedOffsets
