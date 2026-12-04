import NativeColdRanks

/-! Turn a packed, nonempty physical child roster into its stored bank
intervals. Descending into a child retains its entire true physical
extent. A child needing leading or trailing silent padding therefore
gets one ordinary interval, usable again by the child's own roster. -/

namespace UndirectedSSSP.NativeColdAtlas

open NativeColdGeometry (Segment)
open NativeColdIntervals (Range Includes)
open NativeColdRanks (Roster)
open NativeSplitBlocks (Index)

def Holds (r : Range h) (s : Segment) := r.first.val≤s.first ∧ s.last≤r.last.val

variable {A B : Type*} (seg : B → Segment) (xs : Vector B (m+1)) {read : Nat → Option A} {lo hi : Nat}
variable (data : Roster seg read lo hi xs.toList) (r : Range h) (room : ∀i,Holds r (seg (xs.get i)))

private theorem item (i : Fin (m+1)) : xs.get i∈xs.toList := by
  exact Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)

include data in
private theorem before (i j : Fin (m+1)) (order : i.val<j.val) : (seg (xs.get i)).last<(seg (xs.get j)).first := by
  have seen := data.sorted.rel_getElem_of_lt (i:=i.val) (j:=j.val) (by simp) (by simp) order
  change (seg xs[i.val]).last<(seg xs[j.val]).first
  simpa only [Vector.getElem_toList] using seen

def first (i : Fin (m+1)) : Index h := ⟨(seg (xs.get i)).first,by
  have valid := (data.each _ (item xs i)).2.1
  exact (valid.trans (room i).2).trans_lt r.last.isLt⟩

def bands : NativeColdBands.Children r m where
  first := Vector.ofFn (first seg xs data r room)
  inside i := by
    rw [show (Vector.ofFn _).get i=first seg xs data r room i from Vector.getElem_ofFn i.isLt]
    exact ⟨(room i).1,((data.each _ (item xs i)).2.1).trans (room i).2⟩
  ordered := by
    intro i j lt
    dsimp only
    rw [show (Vector.ofFn _).get i=first seg xs data r room i from Vector.getElem_ofFn i.isLt,
      show (Vector.ofFn _).get j=first seg xs data r room j from Vector.getElem_ofFn j.isLt]
    exact ((data.each _ (item xs i)).2.1).trans_lt (before seg xs data i j lt)

theorem position (i : Fin (m+1)) : ((bands seg xs data r room).first.get i).val=(seg (xs.get i)).first :=
  congrArg Fin.val (Vector.getElem_ofFn (f:=first seg xs data r room) i.isLt)

theorem covers (i : Fin (m+1)) : Holds ((bands seg xs data r room).row i) (seg (xs.get i)) := by
  let c := bands seg xs data r room
  have exact_ : (c.first.get i).val=(seg (xs.get i)).first := position seg xs data r room i
  have lower := (c.contains_first i).1
  refine ⟨lower.trans_eq exact_,?_⟩
  change (seg (xs.get i)).last≤(c.upper i).val
  unfold NativeColdBands.Children.upper
  split
  · rename_i more
    let nxt : Fin (m+1) := ⟨i.val+1,more⟩
    have lt : (seg (xs.get i)).last<(seg (xs.get nxt)).first := before seg xs data i nxt (Nat.lt_succ_self _)
    have atNext : (c.first.get nxt).val=(seg (xs.get nxt)).first := position seg xs data r room nxt
    change (seg (xs.get i)).last≤(c.first.get nxt).val-1;omega
  · exact (room i).2

end UndirectedSSSP.NativeColdAtlas
