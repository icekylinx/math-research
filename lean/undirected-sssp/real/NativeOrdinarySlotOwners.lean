import NativeOrdinaryFinalProbe
import NativeOrdinaryBandOwners
import NativeOrdinaryPieceBands

/-! Invert the actual tape and directory on packet slots, including endpoints of the physical child ranges. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinarySlotOwners
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeBranchPieceBanks (contents indices)
open NativeOrdinaryPieceLayout (block)
open NativeOrdinaryPieceGeometry (bands)
open NativeBranchDispatch (atom)
open NativeColdIntervals (Within)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r ok
local notation "band" => bands P r ok
local notation "kids" => NativeBranchPieceChildren.anchors P r
local notation "C" => Fin (r.2.tail.length+1)
local notation "H" => NativeBranchPieceAccess.height P r.1


local notation "extents" => NativeBranchPieceAccess.region P
local notation "area" => NativeOrdinaryWorldBanks.scope P extents r

theorem span : area=(plan).range := by
  have ext {d : Nat} (a b : NativeColdIntervals.Range d) (f : a.first=b.first) (l : a.last=b.last) : a=b := by
    cases a
    cases b
    cases f
    cases l
    rfl
  have ends := NativeOrdinaryPieceGeometry.ends P r ok
  have at_ (i : C) : ((NativeBranchPieceAccess.directory P r).bounds.get i)=extents (r).1 ((kids).get i) :=
    Vector.getElem_map _ i.isLt
  rw [at_ 0,at_ (Fin.last (r).2.tail.length)] at ends
  exact ext _ _ ends.1.symm ends.2.symm

theorem owner (i : C) (x : Fin n) (slot_ : NativeSplitBlocks.Index H)
    (atSlot : (plan).slots.names.get slot_=some x)
    (inside : NativeColdIntervals.Includes ((plan).child.bounds.get i) slot_) :
    atom P x=atom P ((kids).get i) := by
  let rep := (kids).get i
  let b := block P rep
  let seeds := (r).2.sites
  have hi : i.val<seeds.length := i.isLt
  obtain ⟨left,right,parts⟩ := NativeOrdinaryPieceLayout.contiguous P r ok
  let low := (seeds.take i.val).flatMap (block P)
  let high := (seeds.drop (i.val+1)).flatMap (block P)
  let before := left++low
  let after_ := high++right
  have split : seeds=seeds.take i.val++rep::seeds.drop (i.val+1) :=
    (List.take_append_drop i.val seeds).symm.trans (congrArg (seeds.take i.val++·) (List.drop_eq_getElem_cons hi))
  have stored : (contents P).get (r).1=before++b++after_ := by
    rw [parts]
    change left++seeds.flatMap (block P)++right=_
    conv_lhs => rw [split]
    simp [before,after_,low,high,b,List.flatMap_append,List.append_assoc]
  have ext := NativeOrdinaryPieceBands.extent P r rep before after_ stored
  have bounds : (plan).child.bounds.get i=extents (r).1 rep := Vector.getElem_map _ i.isLt
  rw [bounds] at inside
  obtain ⟨lo,up⟩ := inside
  change (extents (r).1 rep).first.val=before.length ∧
    (extents (r).1 rep).last.val+1=before.length+b.length at ext
  let pos : Fin b.length := ⟨slot_.val-before.length,by omega⟩
  let who := b.get pos
  have bsplit : b=b.take pos.val++who::b.drop (pos.val+1) :=
    (List.take_append_drop pos.val b).symm.trans (congrArg (b.take pos.val++·) (List.drop_eq_getElem_cons pos.isLt))
  have located : (contents P).get (r).1=(before++b.take pos.val)++who::(b.drop (pos.val+1)++after_) := by
    rw [stored]
    conv_lhs => rw [bsplit]
    simp [List.append_assoc]
  have coordinate := NativeOrdinaryPieceLayout.position P r (before++b.take pos.val) (b.drop (pos.val+1)++after_) who located
  have where_ : NativeSplitRuns.handle (indices P (r).1 who)=slot_ := by
    apply Fin.ext
    change (indices P (r).1 who).val=slot_.val
    rw [coordinate,List.length_append,List.length_take,min_eq_left pos.isLt.le]
    change before.length+(slot_.val-before.length)=slot_.val
    omega
  have owned : atom P who=atom P rep :=
    (NativeBareComponents.group_at ..).mp (List.get_mem b pos)
  have listed : rep∈(r).2.sites := List.mem_iff_get.mpr ⟨i.cast (by simp [NativeBranchWidthRuns.Run.sites]),rfl⟩
  have piece := (NativeBranchPieces.atomic P owned).trans (congrArg Prod.fst ((NativeBranchPieceCalendars.members P ok rep).mp listed).2.1)
  have read := NativeOrdinaryFinalProbe.name P k who piece
  rw [where_,atSlot] at read
  exact (congrArg (atom P) (Option.some.inj read)).trans owned

theorem cached (leaf : NativeSplitBlocks.Index H) (x : Fin n) (i : C)
    (within : NativeColdIntervals.Includes area leaf) (named : (plan).slots.names.get leaf=some x)
    (found : NativeColdPivot.child (plan).child leaf=some i) :
    atom P x=atom P ((kids).get i) := by
  rw [span P k] at within
  obtain ⟨j,inside⟩ := NativeOrdinaryBandOwners.contains (band) leaf within
  rw [←NativeOrdinaryPieceGeometry.indexed P r ok j] at inside
  have belongs := owner P k j x leaf named inside
  have pos : NativeSplitRuns.handle (indices P (r).1 x)=leaf := by
    have same := (plan).slots.inverse leaf x named
    rw [NativeOrdinaryFinalProbe.tape P k] at same
    exact same
  have known := NativeBranchPieceAccess.resolve P k ⟨j.val,j.isLt⟩ x belongs
  change NativeColdPivot.child (plan).child (NativeSplitRuns.handle (indices P (r).1 x))=some j at known
  rw [pos,found] at known
  rw [Option.some.inj known]
  exact belongs

end UndirectedSSSP.NativeOrdinarySlotOwners
