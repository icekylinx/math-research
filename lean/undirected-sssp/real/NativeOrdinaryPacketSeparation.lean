import NativeOrdinaryBandDirectory
import NativeOrdinarySlotOwners

/-! Distinct packets in one shared bank have disjoint physical leaf spans. The proof reads the common directory at an alleged overlap and recovers both packets' actual rank run from that one site. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketSeparation
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows sites)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeColdIntervals (Range Includes)
open NativeOrdinaryPieceLayout (block)
open NativeBranchPieceBanks (contents)
open NativeBranchDispatch (atom)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m h : Nat} (P : Input n m h)
local notation "I" => Fin (rows P).length
local notation "area" => fun (k : I) => NativeOrdinaryWorldBanks.scope P (NativeBranchPieceAccess.region P) (entry P k)

theorem unique : (rows P).Nodup := by
  rw [rows,List.nodup_flatMap]
  constructor
  · intro a _
    have order := NativeBranchWidthRuns.ordered (NativeBranchPieceCalendars.rank P) _ (NativeBranchPieceCalendars.sorted P a)
    have distinct := order.imp (fun {x y} lt eq => by subst y;exact (lt_irrefl _ lt))
    have shape : (NativeBranchPieceCalendars.packets P).get a=NativeBranchWidthRuns.groups (NativeBranchPieceCalendars.rank P) (NativeBranchPieceCalendars.input P a) :=
      Vector.getElem_map _ a.isLt
    rw [shape]
    exact distinct.map (fun _ _ eq => (Prod.mk.inj eq).2)
  · apply (List.nodup_finRange _).imp
    intro a b different
    apply List.disjoint_left.mpr
    intro z ha hb
    obtain ⟨x,_,ea⟩ := List.mem_map.mp ha
    obtain ⟨y,_,eb⟩ := List.mem_map.mp hb
    exact different (congrArg Prod.fst (ea.trans eb.symm))

private theorem determined (i k : I) (eq : NativeBranchPieceCalendars.key P (entry P i)=NativeBranchPieceCalendars.key P (entry P k)) : i=k := by
  have part : (entry P i).1=(entry P k).1 := congrArg Prod.fst eq
  have order := (NativeBranchPieceCalendars.ordering P (registered P i)).trans
    ((congrArg (NativeBranchGapBills.roster P) eq).trans (NativeBranchPieceCalendars.ordering P (registered P k)).symm)
  have run (a b : NativeBranchWidthRuns.Run (Fin n)) (same : a.sites=b.sites) : a=b := by
    cases a with
    | mk a as => cases b with
      | mk b bs => obtain ⟨rfl,rfl⟩ := List.cons.inj same;rfl
  have same : (rows P).get i=(rows P).get k := Prod.ext part (run _ _ order)
  exact (List.nodup_iff_injective_get.mp (unique P)) same

theorem named (k : I) (x : Nat) (lo : (area k).first.val≤x) (hi : x≤(area k).last.val) :
    ∃v,((contents P).get (entry P k).1).toArray[x]?=some v ∧ v∈sites P (entry P k) := by
  let r := entry P k
  let ok := registered P k
  let b := NativeOrdinaryPieceGeometry.bands P r ok
  let plan := NativeBranchPieceScan.compile P r ok
  let idx : NativeSplitBlocks.Index (NativeBranchPieceAccess.height P r.1) := ⟨x,hi.trans_lt (area k).last.isLt⟩
  have inside : Includes plan.range idx := NativeOrdinarySlotOwners.span P k ▸ (show Includes (area k) idx from ⟨lo,hi⟩)
  have covered : Includes (b.span 0 (Fin.last r.2.tail.length) (Nat.zero_le _)) idx := (NativeCappedBands.full b).symm ▸ inside
  obtain ⟨c,_,_,in_⟩ := NativeOrdinaryBandDirectory.cover b _ _ _ idx covered
  have belongs : Includes (plan.child.bounds.get c) idx := (NativeOrdinaryPieceGeometry.indexed P r ok c).symm ▸ in_
  obtain ⟨v,at_,owned,_⟩ := NativeOrdinaryBandDirectory.resident P k c idx belongs
  have addr : (NativeBranchPieceAccess.handles P r.1).names.get idx=((contents P).get r.1).toArray[x]? := Vector.getElem_ofFn idx.isLt
  have rep : (NativeBranchPieceChildren.anchors P r).get c∈r.2.sites :=
    List.get_mem r.2.sites (⟨c.val,c.isLt⟩ : Fin r.2.sites.length)
  exact ⟨v,addr.symm.trans (by rw [←NativeOrdinaryFinalProbe.tape P k];exact at_),
    List.mem_flatMap.mpr ⟨_,rep,(NativeBareComponents.group_at ..).mpr owned⟩⟩

theorem apart (i k : I) (piece : (entry P i).1=(entry P k).1) (different : i≠k) :
    (area i).last.val<(area k).first.val ∨ (area k).last.val<(area i).first.val := by
  by_contra! overlap
  let z := max (area i).first.val (area k).first.val
  have inI : z≤(area i).last.val := max_le (area i).ordered overlap.1
  have inK : z≤(area k).last.val := max_le overlap.2 (area k).ordered
  obtain ⟨x,rx,hasX⟩ := named P i z (le_max_left ..) inI
  obtain ⟨y,ry,hasY⟩ := named P k z (le_max_right ..) inK
  rw [piece] at rx
  obtain rfl := Option.some.inj (rx.symm.trans ry)
  have left := (NativeBranchPieceCalendars.matched P (registered P i) hasX).1
  have right := (NativeBranchPieceCalendars.matched P (registered P k) hasY).1
  exact different (determined P i k (left.symm.trans right))

theorem ranges (u v : Packet P) (saved : u∈rows P) (listed : v∈rows P) (one : u.1=v.1) :
    let extent := NativeOrdinaryWorldBanks.scope P (NativeBranchPieceAccess.region P)
    u=v ∨ (extent u).last.val<(extent v).first.val ∨ (extent v).last.val<(extent u).first.val := by
  obtain ⟨i,where_⟩ := List.mem_iff_get.mp saved
  obtain ⟨k,at_⟩ := List.mem_iff_get.mp listed
  have stored : entry P i=u := where_
  have found : entry P k=v := at_
  by_cases eq : i=k
  · subst k;exact .inl (stored.symm.trans found)
  · subst u;subst v
    exact .inr (apart P i k one eq)

end UndirectedSSSP.NativeOrdinaryPacketSeparation
