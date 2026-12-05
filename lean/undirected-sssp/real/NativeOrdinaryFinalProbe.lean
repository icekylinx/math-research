import NativeOrdinaryPieceGeometry
import NativeOrdinaryResumeExhaustion

/-! Every cold residual of an actual exterior packet starts on a real
member of its first atom. The empty leader array used by this driver
therefore suffices for its inclusive final probe. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFinalProbe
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

theorem tape : (plan).slots=NativeBranchPieceAccess.handles P r.1 :=
  NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) r.1

theorem name (u : Fin n) (piece : NativeBranchPieces.piece P u=r.1) :
    (plan).slots.names.get (NativeSplitRuns.handle (indices P r.1 u))=some u := by
  rw [tape]
  let pos := indices P r.1 u
  let raw := ((contents P).get r.1).toArray
  have small : pos.val<raw.size := by simpa [raw] using pos.isLt
  change (Vector.ofFn (fun i : Fin (2^H) => raw[i.val]?)).get (NativeSplitRuns.handle pos)=_
  calc
    _ = raw[(NativeSplitRuns.handle pos).val]? := Vector.getElem_ofFn (NativeSplitRuns.handle pos).isLt
    _ = some u := by
      change raw[pos.val]?=some u
      rw [getElem?_pos raw pos.val small]
      apply congrArg some
      change ((contents P).get r.1).get (indices P r.1 u)=u
      rw [←piece]
      exact NativeBranchPieceBanks.address P u

theorem entrance (i : C) :
    ∃u,(plan).slots.names.get (((plan).child.bounds.get i).first)=some u ∧
      NativeColdPivot.child (plan).child (((plan).child.bounds.get i).first)=some i := by
  let rep := (kids).get i
  let b := block P rep
  let u := b.headD rep
  have present : u∈b := by
    have live := NativeOrdinaryPieceLayout.nonempty P rep
    cases eq : b with
    | nil => exact (live eq).elim
    | cons x xs => simp [u,eq]
  have own : atom P u=atom P rep := (NativeBareComponents.group_at ..).mp present
  obtain ⟨left,right,parts⟩ := NativeOrdinaryPieceLayout.contiguous P r ok
  let roster := r.2.sites
  let past := left++(roster.take i.val).flatMap (block P)
  let rest := (roster.drop (i.val+1)).flatMap (block P)++right
  have bound : i.val<roster.length := i.isLt
  have split : roster=roster.take i.val++rep::roster.drop (i.val+1) :=
    (List.take_append_drop i.val roster).symm.trans (congrArg (roster.take i.val++·) (List.drop_eq_getElem_cons bound))
  have all : (contents P).get r.1=past++b++rest := by
    rw [parts]
    change left++roster.flatMap (block P)++right=_
    conv_lhs => rw [split]
    simp [past,rest,List.flatMap_append,List.append_assoc,b]
  have at_ := NativeOrdinaryPieceBands.extent P r rep past rest all
  have first : (indices P r.1 u).val=past.length := by
    apply NativeOrdinaryPieceLayout.position P r past (b.tail++rest)
    rw [all]
    change past++b++rest=past++u::(b.tail++rest)
    cases eq : b with
    | nil => exact ((NativeOrdinaryPieceLayout.nonempty P rep) eq).elim
    | cons a xs => simp [u,eq]
  have ptr : (plan).child.bounds.get i=NativeBranchPieceAccess.region P r.1 rep := Vector.getElem_map _ i.isLt
  have cell : ((plan).child.bounds.get i).first=NativeSplitRuns.handle (indices P r.1 u) := by
    apply Fin.ext
    rw [ptr,at_.1]
    exact first.symm
  have repIn : rep∈r.2.sites := List.get_mem _ (⟨i.val,bound⟩ : Fin r.2.sites.length)
  have active := (NativeBranchPieceCalendars.members P ok rep).mp repIn
  have part := (NativeBranchPieces.atomic P own).trans (congrArg Prod.fst active.2.1)
  refine ⟨u,?_,?_⟩
  · rw [cell];exact name P k u part
  · rw [cell]
    exact NativeBranchPieceAccess.resolve P k ⟨i.val,bound⟩ u own

theorem responds (j : Nat) (final_ : NativeColdForce.finalCell (NativeOrdinaryExteriorHistory.frame P r ok j)=true)
    (i l : C) (ordered : i.val≤l.val) (bits : Vector Bool (r.2.tail.length+1))
    (s : NativeOrdinaryWorldBanks.Physical P r.1) (unused : ∀a,s.store.machine.finished a=false)
    (off : bits.get i=false) :
    let f := NativeOrdinaryExteriorHistory.frame P r ok j
    (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child f ((band).span i l ordered) bits s).pivot.isSome := by
  let range := (band).span i l ordered
  obtain ⟨u,named,cached⟩ := entrance P k i
  let f := NativeOrdinaryExteriorHistory.frame P r ok j
  have indexed := NativeOrdinaryPieceGeometry.indexed P r ok i
  have first : range.first=((plan).child.bounds.get i).first := by
    change ((band).row i).first=_
    exact congrArg NativeColdIntervals.Range.first indexed.symm
  have head : NativeColdForce.head ((plan).child.bounds.get 0).first ((#[] : Array (NativeSplitBlocks.Index H))[(plan).child.sentinel]?.getD range.first) range=range.first := by
    simp [NativeColdForce.head]
  apply NativeColdForceLaw.responds (plan).slots #[] (plan).gaps (plan).child f final_ range bits s u i
  · rw [head,first];exact named
  · rw [head,first];exact cached
  · exact unused u
  · exact off
  · rw [indexed]
    exact (NativeCappedBands.members band i l i ordered).mpr ⟨le_rfl,ordered⟩

end UndirectedSSSP.NativeOrdinaryFinalProbe
