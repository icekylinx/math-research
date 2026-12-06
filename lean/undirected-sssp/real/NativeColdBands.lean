import NativeColdIntervals

/-! Extend the nonempty physical child intervals across silent padding.
Only actual first registered leaf ranks separate adjacent children. Thus
every surviving numerical range contains a real child representative,
including the original range's leading or trailing virtual run. -/

noncomputable section
namespace UndirectedSSSP.NativeColdBands

open NativeSplitBlocks (Index)
open NativeColdIntervals (Range Within Includes)

structure Children (r : Range h) (m : Nat) where
  first : Vector (Index h) (m+1)
  inside : ∀i,Includes r (first.get i)
  ordered : StrictMono (fun i => (first.get i).val)

namespace Children

variable {r : Range h} (c : Children r m)

def lower (i : Fin (m+1)) : Index h := if i.val=0 then r.first else c.first.get i

def upper (i : Fin (m+1)) : Index h :=
  if ok : i.val+1<m+1 then
    let next := c.first.get ⟨i.val+1,ok⟩
    ⟨next.val-1,(Nat.sub_le ..).trans_lt next.isLt⟩
  else r.last

theorem contains_first (i : Fin (m+1)) : (c.lower i).val≤(c.first.get i).val ∧ (c.first.get i).val≤(c.upper i).val := by
  constructor
  · unfold lower;split
    · exact (c.inside i).1
    · exact le_rfl
  · unfold upper;split
    · rename_i ok
      have before := c.ordered (a:=i) (b:=⟨i.val+1,ok⟩) (Nat.lt_succ_self _)
      dsimp only at before
      change (c.first.get i).val≤(c.first.get ⟨i.val+1,ok⟩).val-1;omega
    · exact (c.inside i).2

def row (i : Fin (m+1)) : Range h := ⟨c.lower i,c.upper i,(c.contains_first i).1.trans (c.contains_first i).2⟩

theorem adjacent (i : Fin m) : (c.row i.castSucc).last.val+1=(c.row i.succ).first.val := by
  have bound : i.castSucc.val+1<m+1 := i.succ.isLt
  have positive : (c.first.get i.castSucc).val<(c.first.get i.succ).val := c.ordered (Fin.castSucc_lt_succ (i:=i))
  have nonzero : i.succ.val≠0 := Nat.succ_ne_zero _
  change (c.upper i.castSucc).val+1=(c.lower i.succ).val
  rw [lower,ite_eq_right nonzero,upper,dite_eq_left bound]
  change (c.first.get i.succ).val-1+1=(c.first.get i.succ).val
  omega

theorem separated {i j : Fin (m+1)} (before : i.val<j.val) : (c.row i).last.val<(c.row j).first.val := by
  have next : i.val+1<m+1 := Nat.lt_of_le_of_lt before j.isLt
  let a : Fin m := ⟨i.val,by omega⟩
  have same : a.castSucc=i := Fin.ext rfl
  have plus := c.adjacent a
  rw [same] at plus
  have monotone := c.ordered.monotone (a:=a.succ) (b:=j) before
  have nz : j.val≠0 := by omega
  change (c.row i).last.val+1=(c.lower a.succ).val at plus
  have aNz : a.succ.val≠0 := Nat.succ_ne_zero _
  rw [lower,ite_eq_right aNz] at plus
  change (c.row i).last.val<(c.lower j).val
  rw [lower,ite_eq_right nz]
  omega

def span (i j : Fin (m+1)) (ordered : i.val≤j.val) : Range h :=
  ⟨(c.row i).first,(c.row j).last,by
    rcases lt_or_eq_of_le ordered with lt|eq
    · exact (c.row i).ordered.trans ((c.separated lt).le.trans (c.row j).ordered)
    · exact (Fin.ext eq) ▸ (c.row i).ordered⟩

/-- Every nonempty residual starts with a real registered representative.
The test for a surviving range is exactly the integer child-rank test. -/
theorem residuals (i k j : Fin (m+1)) (ik : i.val≤k.val) (kj : k.val≤j.val) :
    let whole := c.span i j (ik.trans kj)
    (whole.first.val<(c.row k).first.val ↔ i.val<k.val) ∧
    ((c.row k).last.val<whole.last.val ↔ k.val<j.val) ∧
    Includes whole (c.first.get i) ∧ Includes whole (c.first.get j) := by
  have l : (c.row i).first.val<(c.row k).first.val ↔ i.val<k.val := by
    refine ⟨fun lt => lt_of_le_of_ne ik (fun eq => (ne_of_lt lt) (congrArg (fun x => (c.row x).first.val) (Fin.ext eq))),?_⟩
    exact fun lt => (c.row i).ordered.trans_lt (c.separated lt)
  have u : (c.row k).last.val<(c.row j).last.val ↔ k.val<j.val := by
    refine ⟨fun lt => lt_of_le_of_ne kj (fun eq => (ne_of_lt lt) (congrArg (fun x => (c.row x).last.val) (Fin.ext eq))),?_⟩
    exact fun lt => (c.separated lt).trans_le (c.row j).ordered
  have inside (x : Fin (m+1)) (ix : i.val≤x.val) (xj : x.val≤j.val) :
      Includes (c.span i j (ik.trans kj)) (c.first.get x) :=
    ⟨(c.contains_first i).1.trans (c.ordered.monotone ix),(c.ordered.monotone xj).trans (c.contains_first j).2⟩
  exact ⟨l,u,inside i le_rfl (ik.trans kj),inside j (ik.trans kj) le_rfl⟩

end Children
end UndirectedSSSP.NativeColdBands
