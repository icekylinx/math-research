import NativeOrdinaryPieceLayout

/-! Recover the physical endpoint pair of each installed positive child
from the cumulative block lengths of the actual shared split bank. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPieceBands
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchPieceAccess (region)
open NativeBranchPieceBanks (contents indices)
open NativeOrdinaryPieceLayout (block position nonempty)
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)

theorem extent (v : Fin n) (xs ys : List (Fin n)) (layout : (contents P).get r.1=xs++block P v++ys) :
    (region P r.1 v).first.val=xs.length ∧ (region P r.1 v).last.val+1=xs.length+(block P v).length := by
  let b := block P v
  have yes : b≠[] := nonempty P v
  have head : (indices P r.1 (b.headD v)).val=xs.length := by
    apply position P r xs (b.tail++ys)
    rw [layout]; change xs++b++ys=_
    cases eq : b with
    | nil => exact (yes eq).elim
    | cons x tail => simp
  have last : (indices P r.1 (b.getLastD v)).val=(xs++b.dropLast).length := by
    apply position P r (xs++b.dropLast) ys
    rw [layout];change xs++b++ys=(xs++b.dropLast)++b.getLastD v::ys
    have eq : b.getLastD v=b.getLast yes := by rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast yes];rfl
    rw [eq]
    simpa only [List.append_assoc,List.singleton_append] using congrArg (fun z => xs++z++ys) (List.dropLast_concat_getLast yes).symm
  rw [List.length_append,List.length_dropLast] at last
  have count : 0<b.length := List.length_pos_iff.mpr yes
  change min (indices P r.1 (b.headD v)).val (indices P r.1 (b.getLastD v)).val=xs.length ∧
    max (indices P r.1 (b.headD v)).val (indices P r.1 (b.getLastD v)).val+1=xs.length+b.length
  omega

local notation "C" => Fin (r.2.tail.length+1)
local notation "child" => (NativeBranchPieceChildren.anchors P r).get
local notation "directory" => NativeBranchPieceAccess.directory P r

def offset (i : C) := ((r.2.sites.take i.val).flatMap (block P)).length

include saved in
theorem locations : ∃start : Nat,∀i : C,
    ((directory).bounds.get i).first.val=start+offset P r i ∧
    ((directory).bounds.get i).last.val+1=start+offset P r i+(block P (child i)).length := by
  obtain ⟨left,right,parts⟩ := NativeOrdinaryPieceLayout.contiguous P r saved
  refine ⟨left.length,?_⟩
  intro i
  let seeds := r.2.sites
  have hi : i.val<seeds.length := i.isLt
  let low := (seeds.take i.val).flatMap (block P)
  let high := (seeds.drop (i.val+1)).flatMap (block P)
  have split : seeds=seeds.take i.val++child i::seeds.drop (i.val+1) :=
    (List.take_append_drop i.val seeds).symm.trans (congrArg (seeds.take i.val++·) (List.drop_eq_getElem_cons hi))
  have stored : (contents P).get r.1=(left++low)++block P (child i)++(high++right) := by
    rw [parts]
    change left++seeds.flatMap (block P)++right=_
    conv_lhs => rw [split]
    simp [low,high,List.flatMap_append,List.append_assoc]
  have result := extent P r (child i) (left++low) (high++right) stored
  have bound : (directory).bounds.get i=region P r.1 (child i) := Vector.getElem_map _ i.isLt
  rw [bound]
  simpa only [List.length_append,low,seeds,offset] using result

end UndirectedSSSP.NativeOrdinaryPieceBands
