import NativeOrdinaryAgendaTickets
import NativeGraftEnumeration

/-! A single traversal of the topologically ordered agenda reads each
posted packet reference exactly once. Ties across components preserve
all subscriptions; the same packet cannot be called twice at one event. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryTicketDispatch
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryAgendaTickets (destination queue base decode)
set_option quotPrecheck false
set_option maxHeartbeats 450000
variable {n m h : Nat} (P : Input n m h)
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "agenda" => NativeBranchAgenda.rows G
local notation "A" => Fin (agenda).length
local notation "tickets" => NativeBranchPieceEvents.tickets P
local notation "tab" => BusinessIndex.bucketed (destination P) tickets
local notation "order" => NativeBranchEvaluation.order P
local notation "issue" => fun z : Packet P × Nat =>
  (List.range (NativeBranchPayments.count G (horizon P z.1))).map (fun j => (base P z.1+j,z.2))

private theorem shape : tickets=(rows P).zipIdx.flatMap issue := rfl

theorem unique : (tickets).Nodup := by
  rw [shape,List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro e _
    exact (List.nodup_range).map (fun _ _ eq => Nat.add_left_cancel (congrArg Prod.fst eq))
  · have nd : ((rows P).zipIdx.map Prod.snd).Nodup := by rw [List.zipIdx_map_snd];exact List.nodup_range' _
    have distinct := List.pairwise_map.mp nd
    apply distinct.imp
    intro a b ne
    apply List.disjoint_left.mpr
    intro z zl zr
    obtain ⟨j,_,ej⟩ := List.mem_map.mp zl
    obtain ⟨k,_,ek⟩ := List.mem_map.mp zr
    exact ne (congrArg (Prod.snd : Nat×Nat→Nat) (ej.trans ek.symm))

private theorem bound (z : Nat×Nat) (held : z∈tickets) : z.1<(agenda).length := by
  rw [shape] at held
  obtain ⟨⟨r,k⟩,row,inside⟩ := List.mem_flatMap.mp held
  obtain ⟨j,small,rfl⟩ := List.mem_map.mp inside
  have saved : r∈rows P := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp row)).2 ▸
    List.getElem_mem (by exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp row)).1)
  have read := NativeBranchPieceEvents.read P saved (List.mem_range.mp small)
  exact (List.getElem?_eq_some_iff.mp read).1

private theorem same (a : A) (z : Nat×Nat) (held : z∈(tab).get a) : z.1=a.val := by
  rw [BusinessIndex.bucketed_at] at held
  have key := of_decide_eq_true (List.mem_filter.mp held).2
  rw [destination,dite_eq_left (bound P z (List.mem_filter.mp held).1)] at key
  exact congrArg Fin.val (Option.some.inj key)

theorem once (a : A) : ((queue P).get a).Nodup := by
  have read : (queue P).get a=((tab).get a).map Prod.snd := Vector.getElem_map _ a.isLt
  rw [read]
  have distinct : ((tab).get a).Nodup := by rw [BusinessIndex.bucketed_at];exact (unique P).filter _
  apply List.pairwise_map.mpr
  apply distinct.imp_of_mem
  intro x y hx hy ne equiv
  exact ne (Prod.ext ((same P a x hx).trans (same P a y hy).symm) equiv)

def run {S : Type*} (visit : A→Nat→S→S) (s : S) :=
  let boxes := queue P
  (order).foldl (fun st e => (boxes.get e).foldl (fun acc k => visit e k acc) st) s

def stream := (order).flatMap (fun a => ((queue P).get a).map (fun k => (a,k)))

theorem fold {S : Type*} (visit : A→Nat→S→S) (s : S) :
    run P visit s=(stream P).foldl (fun acc z => visit z.1 z.2 acc) s := by
  let boxes := queue P
  have emit (es : List A) (st : S) :
    es.foldl (fun u e => (boxes.get e).foldl (fun acc k => visit e k acc) u) st=
    (es.flatMap (fun a => (boxes.get a).map (fun k => (a,k)))).foldl (fun acc z => visit z.1 z.2 acc) st := by
    induction es generalizing st with
    | nil => rfl
    | cons e es ih =>
      simp only [List.foldl_cons,List.flatMap_cons,List.foldl_append,List.foldl_map]
      exact ih _
  exact emit _ _

theorem inventory : ((stream P).map (fun z => (z.1.val,z.2))).Perm tickets := by
  have byRow (e : A) : (((queue P).get e).map (fun k => (e,k))).map (fun z => (z.1.val,z.2))=(tab).get e := by
    have read : (queue P).get e=((tab).get e).map Prod.snd := Vector.getElem_map _ e.isLt
    rw [read,List.map_map,List.map_map]
    change ((tab).get e).map (fun z => (e.val,z.2))=(tab).get e
    exact (List.map_congr_left (f:=fun z : Nat×Nat => (e.val,z.2)) (g:=id)
      (fun x hx => Prod.ext (same P e x hx).symm rfl)).trans (List.map_id _)
  have ordered : (order).Perm (List.finRange (agenda).length) :=
    (List.reverse_perm _).trans (NativeIntegerBuckets.perm _ _)
  rw [stream,List.map_flatMap]
  simp_rw [byRow]
  exact (ordered.flatMap (fun _ _ => List.Perm.refl _)).trans (NativeGraftEnumeration.bucket_inventory (destination P) tickets (fun x hx =>
    ⟨⟨x.1,bound P x hx⟩,by simp [destination,bound P x hx]⟩))

theorem volume : (stream P).length≤321*n := by
  have len := (inventory P).length_eq
  rw [List.length_map] at len
  exact len.le.trans (NativeBranchPieceEvents.volume P)

end UndirectedSSSP.NativeOrdinaryTicketDispatch
