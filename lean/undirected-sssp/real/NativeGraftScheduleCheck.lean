import MSTTreeBuilder
import Mathlib.Data.List.Perm.Subperm

/-! Project a larger finite source preorder to the old source slots.
Check the length and one dense occupancy flag per slot. The check is
total for arbitrary streams and is the identity on every permutation. -/
namespace UndirectedSSSP.NativeGraftScheduleCheck
def lower (n extra : Nat) (x : Fin (n+extra)) : Option (Fin n) :=
  if h : x.val<n then some ⟨x.val,h⟩ else none

theorem lower_iff {n extra : Nat} (x : Fin (n+extra)) (y : Fin n) : lower n extra x=some y ↔ x.val=y.val := by
  unfold lower
  split
  · simp [Fin.ext_iff]
  · rename_i bound
    exact ⟨fun nope => by contradiction,fun eq => (bound (eq ▸ y.isLt)).elim⟩

theorem projected {n extra : Nat} (xs : List (Fin (n+extra))) (complete : xs.Perm (List.finRange (n+extra))) :
    (xs.filterMap (lower n extra)).Perm (List.finRange n) := by
  have nd : (xs.filterMap (lower n extra)).Nodup := by
    apply List.pairwise_filterMap.mpr
    apply (complete.nodup_iff.mpr (List.nodup_finRange _)).imp
    intro a b diff x left y right eq
    have l := (lower_iff a x).mp left
    have r := (lower_iff b y).mp right
    exact diff (Fin.ext (l.trans ((congrArg Fin.val eq).trans r.symm)))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
  intro x
  refine ⟨fun _ => List.mem_finRange _,fun _ => ?_⟩
  let y : Fin (n+extra) := ⟨x.val,by have := x.isLt;omega⟩
  exact List.mem_filterMap.mpr ⟨y,complete.mem_iff.mpr (List.mem_finRange _),(lower_iff y x).mpr rfl⟩

def test {n : Nat} (xs : List (Fin n)) : Bool :=
  let present := MSTTreeBuilder.flagIds n xs
  decide (xs.length=n) && (List.finRange n).all (fun x => present.get x)

theorem passed {n : Nat} (xs : List (Fin n)) : test xs=true ↔ xs.Perm (List.finRange n) := by
  have bit (x : Fin n) : (MSTTreeBuilder.flagIds n xs).get x=true ↔ x∈xs := MSTTreeBuilder.flagged _ _
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bit]
  constructor
  · rintro ⟨len,all⟩
    exact ((List.subperm_of_subset (List.nodup_finRange _) (fun x h => all x h)).perm_of_length_le (by simpa using len.le)).symm
  · intro perm
    exact ⟨perm.length_eq.trans List.length_finRange,fun x _ => perm.mem_iff.mpr (List.mem_finRange x)⟩

def checked {n : Nat} (xs : List (Fin n)) : List (Fin n) := if test xs then xs else List.finRange n

theorem complete {n : Nat} (xs : List (Fin n)) : (checked xs).Perm (List.finRange n) := by
  unfold checked
  split
  · exact (passed xs).mp (by assumption)
  · rfl

theorem identity {n : Nat} (xs : List (Fin n)) (valid : xs.Perm (List.finRange n)) : checked xs=xs := by
  simp [checked,(passed xs).mpr valid]

end UndirectedSSSP.NativeGraftScheduleCheck
