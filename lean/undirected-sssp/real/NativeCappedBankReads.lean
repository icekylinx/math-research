import NativeCappedAuxNames

/-! Read the exact Euler entries used by real child lookups, including
both tables addressed by the private sentinel. No uniqueness or
scatter-read condition is delegated to an evaluator. -/

namespace UndirectedSSSP.NativeCappedBankReads

open NativeColdAuxiliary (Aux Key write)
open NativeColdOffsets (Bank encode entries stopRow firstRow build)
open NativeColdDirectory (erase)
open NativeClockLCA (offset size)
open NativeMergePointers (scatter)
open NativeSplitBlocks (Index)
open NativeCappedAuxNames (label labels)
open MarkTree (Site)

private theorem encoded (n j : Nat) (i : Fin n) : encode n j=some i ↔ j=i.val := by
  by_cases valid : j<n
  · simp [encode,valid,Fin.ext_iff]
  · have diff : j≠i.val := fun same => valid (same ▸ i.isLt)
    simp [encode,valid,diff]

theorem offsets (t : MarkTree.Tree ℝ) : Function.Injective (@offset t) := by
  induction t with
  | vertex b => rintro ⟨⟩ ⟨⟩ _;rfl
  | join l w r il ir =>
    intro x y eq
    cases x with
    | left a => cases y with
      | left b => exact congrArg Site.left (il (Nat.add_left_cancel eq))
      | right b => have lt := NativeClockLCA.offset_lt a;unfold offset at eq;omega
    | right a => cases y with
      | left b => have lt := NativeClockLCA.offset_lt b;unfold offset at eq;omega
      | right b => exact congrArg Site.right (ir (Nat.add_left_cancel eq))

theorem leaf (t : Aux) (uniq : (labels t).Nodup) (h n : Nat) (i : Index h) (x : Site (erase t.tree)) (found : t.key x=.real i.val) :
    (build h n t).leaves.get i=offset x := by
  apply NativeColdOffsets.leaf h n t x i found
  intro y same
  exact NativeCappedAuxNames.injective t uniq (congrArg label (same.trans found.symm))

theorem sentinel (t : Aux) (uniq : (labels t).Nodup) (h n : Nat) (i : Fin n) (first : Nat) (x : Site (erase t.tree))
    (found : t.key x=.sentinel i.val first) : (build h n t).stops[i.val]?.join=some (offset x) := by
  let rows := (entries t).filterMap (stopRow n)
  have seen : (i,offset x)∈rows := List.mem_filterMap.mpr ⟨(.sentinel i.val first,offset x),
    (NativeColdOffsets.at_key ..).mpr ⟨x,found,rfl⟩,by simp [stopRow,(encoded ..).mpr (rfl : i.val=i.val)]⟩
  have same (off : Nat) (hit : (i,off)∈rows) : off=offset x := by
    obtain ⟨⟨k,v⟩,wrote,equal⟩ := List.mem_filterMap.mp hit
    cases k with
    | real | empty => contradiction
    | sentinel j rank =>
      have eq : j=i.val ∧ v=off := by simpa [stopRow,encoded] using equal
      obtain ⟨y,key,num⟩ := (NativeColdOffsets.at_key ..).mp wrote
      have loc : y=x := NativeCappedAuxNames.injective t uniq (by simp [key,found,label,eq.1])
      exact eq.2.symm.trans (num.symm.trans (congrArg offset loc))
  have written := NativeMergePointers.scatter_read rows i _ seen same
  have get : (scatter rows).toArray[i.val]?=some ((scatter rows).get i) := Array.getElem?_eq_getElem (by simp)
  change (scatter rows).toArray[i.val]?.join=_
  rw [get,Option.join_some,written]

theorem head (t : Aux) (h n : Nat) (i : Nat) (first : Index h) (x : Site (erase t.tree))
    (found : t.key x=.sentinel i first.val) : (build h n t).leaders[offset x]?=some first := by
  let max_ := (write t ⟨0,[]⟩).next
  have total : max_=size (erase t.tree) := by simpa [max_] using NativeColdAuxiliary.measured t ⟨0,[]⟩
  let ix : Fin max_ := ⟨offset x,total ▸ NativeClockLCA.offset_lt x⟩
  let rows := (entries t).filterMap (firstRow h max_)
  have taken : (ix,first)∈rows := List.mem_filterMap.mpr ⟨(.sentinel i first.val,offset x),
    (NativeColdOffsets.at_key ..).mpr ⟨x,found,rfl⟩,by
      simp [firstRow,(encoded max_ (offset x) ix).mpr rfl,(encoded ..).mpr (rfl : first.val=first.val)]⟩
  have correct (v : Index h) (hit : (ix,v)∈rows) : v=first := by
    obtain ⟨⟨k,off⟩,wrote,eq⟩ := List.mem_filterMap.mp hit
    cases k with
    | real | empty => contradiction
    | sentinel j rank =>
      obtain ⟨y,atY,offsetY⟩ := (NativeColdOffsets.at_key ..).mp wrote
      have eqs : off=ix.val ∧ rank=v.val := by simpa [firstRow,encoded,Option.bind_eq_some_iff] using eq
      have atX : y=x := offsets _ (offsetY.trans eqs.1)
      rw [atX,found] at atY
      exact Fin.ext (eqs.2.symm.trans (Key.sentinel.inj atY).2.symm)
  let vector := (scatter rows).map (fun p => p.getD (NativeSplitBase.origin h))
  have value : vector.get ix=first := by
    rw [show vector.get ix=((scatter rows).get ix).getD (NativeSplitBase.origin h) from Vector.getElem_map ..,
      NativeMergePointers.scatter_read rows ix _ taken correct];rfl
  have get : vector.toArray[ix.val]?=some (vector.get ix) := Array.getElem?_eq_getElem (by simp)
  exact get.trans (congrArg some value)

end UndirectedSSSP.NativeCappedBankReads
