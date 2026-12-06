import NativeOrdinaryDeadlineProbe

/-! Every real leaf of a current packet band resolves to exactly the numbered atom row containing its physical location, including the middle of a multi-atom cold span. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryBandDirectory
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeBranchPieceBanks (indices contents)
open NativeOrdinaryPieceLayout (block)
open NativeColdIntervals (Range Includes Within)
open NativeBranchDispatch (atom)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1100000

theorem cover {h m : Nat} {area : Range h} (b : NativeColdBands.Children area m)
    (i l : Fin (m+1)) (ord : i.val≤l.val) (x : NativeSplitBlocks.Index h) (hit : Includes (b.span i l ord) x) :
    ∃c : Fin (m+1),i.val≤c.val ∧ c.val≤l.val ∧ Includes (b.row c) x := by
  have find (j : Fin (m+1)) (lo : (b.row 0).first.val≤x.val) (hi : x.val≤(b.row j).last.val) :
      ∃c : Fin (m+1),c.val≤j.val ∧ Includes (b.row c) x := by
    induction j using Fin.induction with
    | zero => exact ⟨0,le_rfl,lo,hi⟩
    | succ j ih =>
      by_cases early : x.val≤(b.row j.castSucc).last.val
      · obtain ⟨c,less,found⟩ := ih early
        exact ⟨c,less.trans (Nat.le_succ _),found⟩
      · refine ⟨j.succ,le_rfl,?_,hi⟩
        rw [←b.adjacent j]
        omega
  have from_ := (NativeCappedBands.members b 0 l i (Nat.zero_le _)).mpr ⟨Nat.zero_le _,ord⟩
  obtain ⟨c,upper,found⟩ := find l (from_.1.trans hit.1) hit.2
  refine ⟨c,?_,upper,found⟩
  by_contra! early
  exact (not_lt_of_ge (hit.1.trans found.2)) (b.separated early)

variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r ok
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "C" => Fin (r.2.tail.length+1)
local notation "child_" => fun (c : C) => (NativeBranchPieceChildren.anchors P r).get c
local notation "band" => NativeOrdinaryPieceGeometry.bands P r ok
local notation "dir" => (plan).child
local notation "slot" => (plan).slots

theorem resident (c : C) (x : NativeSplitBlocks.Index H) (in_ : Includes ((dir).bounds.get c) x) :
    ∃v,(slot).names.get x=some v ∧ atom P v=atom P (child_ c) ∧ NativeColdPivot.child dir x=some c := by
  obtain ⟨left,right,whole⟩ := NativeOrdinaryPieceLayout.contiguous P r ok
  let ps := r.2.sites
  let rep := child_ c
  let b := block P rep
  let pre := left++(ps.take c.val).flatMap (block P)
  let post := (ps.drop (c.val+1)).flatMap (block P)++right
  have idx : c.val<ps.length := c.isLt
  have split_ : ps=ps.take c.val++rep::ps.drop (c.val+1) :=
    (List.take_append_drop c.val ps).symm.trans (congrArg (ps.take c.val++·) (List.drop_eq_getElem_cons idx))
  have section_ : (contents P).get r.1=pre++b++post := by
    rw [whole]
    change left++ps.flatMap (block P)++right=_
    conv_lhs => rw [split_]
    simp [pre,post,b,List.flatMap_append,List.append_assoc]
  have sizes := NativeOrdinaryPieceBands.extent P r rep pre post section_
  have ptr : (dir).bounds.get c=NativeBranchPieceAccess.region P r.1 rep := Vector.getElem_map _ c.isLt
  rw [←ptr] at sizes
  have lo := in_.1
  have hi := in_.2
  have low : pre.length≤x.val := sizes.1 ▸ lo
  have high : x.val<pre.length+b.length := (Nat.lt_succ_of_le hi).trans_eq sizes.2
  let z : Fin b.length := ⟨x.val-pre.length,by omega⟩
  let v := b.get z
  have known : v∈b := List.get_mem _ _
  have own : atom P v=atom P rep := (NativeBareComponents.group_at ..).mp known
  have front : b=b.take z.val++v::b.drop (z.val+1) :=
    (List.take_append_drop z.val b).symm.trans (congrArg (b.take z.val++·) (List.drop_eq_getElem_cons z.isLt))
  have exposed : (contents P).get r.1=(pre++b.take z.val)++v::(b.drop (z.val+1)++post) := by
    rw [section_]
    conv_lhs => rw [front]
    simp only [List.append_assoc,List.cons_append]
  have pos := NativeOrdinaryPieceLayout.position P r (pre++b.take z.val) (b.drop (z.val+1)++post) v exposed
  have same : NativeSplitRuns.handle (indices P r.1 v)=x := by
    apply Fin.ext
    change (indices P r.1 v).val=x.val
    rw [pos,List.length_append,List.length_take,Nat.min_eq_left z.isLt.le]
    dsimp only [z]
    omega
  have repIn : rep∈r.2.sites := List.get_mem _ (⟨c.val,idx⟩ : Fin ps.length)
  have live := (NativeBranchPieceCalendars.members P ok rep).mp repIn
  have piece := (NativeBranchPieces.atomic P own).trans (congrArg Prod.fst live.2.1)
  rw [←same]
  exact ⟨v,NativeOrdinaryFinalProbe.name P k v piece,own,NativeBranchPieceAccess.resolve P k ⟨c.val,idx⟩ v own⟩

theorem resolve (i l : C) (ord : i.val≤l.val) (bits : Vector Bool (r.2.tail.length+1))
    (cold : ∀c : C,i.val≤c.val → c.val≤l.val → bits.get c=false)
    (x : NativeSplitBlocks.Index H) (v : Fin n) (in_ : Includes ((band).span i l ord) x) (named : (slot).names.get x=some v) :
    ∃c : C,NativeColdPivot.child dir x=some c ∧ bits.get c=false ∧ Within ((band).span i l ord) ((dir).bounds.get c) := by
  obtain ⟨c,lo,hi,found⟩ := cover band i l ord x in_
  have eq := NativeOrdinaryPieceGeometry.indexed P r ok c
  obtain ⟨u,at_,_,cached⟩ := resident P k c x (eq.symm ▸ found)
  exact ⟨c,cached,cold _ lo hi,eq.symm ▸ (NativeCappedBands.members band i l c ord).mpr ⟨lo,hi⟩⟩

end UndirectedSSSP.NativeOrdinaryBandDirectory
