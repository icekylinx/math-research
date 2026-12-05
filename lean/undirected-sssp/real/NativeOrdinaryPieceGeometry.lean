import NativeOrdinaryPieceBands

/-! The directory used by each actual exterior probe is the consecutive
children layout of the physical span passed to the capped range scan. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPieceGeometry
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryPieceLayout (block)
open NativeOrdinaryPieceBands (offset)
open NativeColdIntervals (Range)
open NativeSplitBlocks (Index)
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "k" => r.2.tail.length
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "anchors" => NativeBranchPieceChildren.anchors P r
local notation "ptr" => NativeBranchPieceAccess.directory P r
local notation "raw" => (ptr).bounds.get

private theorem next (i : Fin k) : offset P r i.succ=offset P r i.castSucc+(block P ((anchors).get i.castSucc)).length := by
  change ((r.2.sites.take (i.val+1)).flatMap (block P)).length=_
  have hi : i.val<r.2.sites.length := i.castSucc.isLt
  rw [List.take_succ_eq_append_getElem hi,List.flatMap_append,List.length_append,List.flatMap_singleton]
  rfl

include saved in
theorem adjacent (i : Fin k) : (raw i.castSucc).last.val+1=(raw i.succ).first.val := by
  obtain ⟨start,at_⟩ := NativeOrdinaryPieceBands.locations P r saved
  rw [(at_ i.castSucc).2,(at_ i.succ).1,next]
  omega

include saved in
theorem ordered : StrictMono (fun i => (raw i).first.val) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have same := adjacent P r saved i
  have inside := (raw i.castSucc).ordered
  omega

def first := (ptr).bounds.map NativeColdIntervals.Range.first

theorem read (i : Fin (k+1)) : (first P r).get i=(raw i).first := Vector.getElem_map _ i.isLt

theorem ends : (plan).range.first=min (raw 0).first (raw (Fin.last k)).last ∧
    (plan).range.last=max (raw 0).first (raw (Fin.last k)).last := ⟨rfl,rfl⟩

def bands : NativeColdBands.Children (plan).range k where
  first := first P r
  inside i := by
    have order := (ordered P r saved).monotone
    have l := order (Fin.zero_le i)
    have rgt := order (Fin.le_last i)
    have end_ := (raw (Fin.last k)).ordered
    rw [read]
    constructor
    · rw [(ends P r saved).1];exact (min_le_left ..).trans l
    · rw [(ends P r saved).2];exact (rgt.trans end_).trans (le_max_right ..)
  ordered := by simpa only [read] using ordered P r saved

theorem indexed (i : Fin (k+1)) : (plan).child.bounds.get i=(bands P r saved).row i := by
  let b := bands P r saved
  have minmax : (raw 0).first≤(raw (Fin.last k)).last :=
    ((ordered P r saved).monotone (Fin.zero_le _)).trans (raw (Fin.last k)).ordered
  have left : (raw i).first=b.lower i := by
    unfold NativeColdBands.Children.lower
    split
    · rename_i zero
      obtain rfl : i=0 := Fin.ext zero
      rw [(ends P r saved).1,min_eq_left minmax]
    · exact (read P r i).symm
  have right : (raw i).last=b.upper i := by
    unfold NativeColdBands.Children.upper
    split
    · rename_i before
      let p : Fin k := ⟨i.val,by omega⟩
      have same : p.castSucc=i := Fin.ext rfl
      have known := adjacent P r saved p
      rw [same] at known
      apply Fin.ext
      change (raw i).last.val=(b.first.get p.succ).val-1
      rw [show b.first.get p.succ=(raw p.succ).first from read P r p.succ]
      omega
    · rename_i final_
      obtain rfl : i=Fin.last k := Fin.ext (by have := i.isLt;change i.val=k;omega)
      rw [(ends P r saved).2,max_eq_right minmax]
  have ext {h : Nat} (x y : Range h) (one : x.first=y.first) (two : x.last=y.last) : x=y := by
    cases x;cases y;cases one;cases two;rfl
  exact ext (raw i) (b.row i) left right

end UndirectedSSSP.NativeOrdinaryPieceGeometry
