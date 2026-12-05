import NativeOrdinaryDistributedAgenda

/-! Project the real SCC dispatch stream onto the persistent cache for
one packet. Exactly its own contiguous sequence of local clock indices
is delivered, with all intervening visits to other packets removed. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedTickets
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryDistributedAgenda (entry offsets)
open NativeOrdinaryAgendaTickets (decode queue base)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
set_option maxHeartbeats 450000
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "A" => Fin (NativeBranchAgenda.rows G).length
local notation "I" => Fin (rows P).length

def read (k : I) (z : A×Nat) : Option Nat :=
  if z.2=k.val then some (z.1.val-(offsets P).get k) else none

private theorem selection {k j : Nat} (xs : List Nat) (clean : xs.Nodup) :
    xs.filterMap (fun x => if x=k then some j else none) = if k∈xs then [j] else [] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp clean
    by_cases same : a=k
    · subst a;simp [ih tail,fresh]
    · simp [same,Ne.symm same,ih tail]

theorem row (a : A) (k : I) :
    (((queue P).get a).map (fun t => (a,t))).filterMap (read P k)=(decode P (entry P k) a).toList := by
  let r := entry P k
  let tickets := (queue P).get a
  have at_ : (rows P)[k.val]?=some r := List.getElem?_eq_getElem k.isLt
  have offset : (offsets P).get k=base P r := Vector.getElem_map _ k.isLt
  let t := a.val-(offsets P).get k
  have gathered : (tickets.map (fun z => (a,z))).filterMap (read P k)=if k.val∈tickets then [t] else [] := by
    rw [List.filterMap_map]
    exact selection (k:=k.val) (j:=t) tickets (NativeOrdinaryTicketDispatch.once P a)
  rw [gathered]
  by_cases present : k.val∈tickets
  · rw [ite_eq_left present]
    obtain ⟨j,known⟩ := (NativeOrdinaryAgendaTickets.subscribed P r k.val at_ a).mp present
    have eq := (NativeOrdinaryAgendaTickets.decodes P r a j).mp known
    have local_ : t=j := by dsimp only [t];rw [offset,eq.1,Nat.add_sub_cancel_left]
    rw [show decode P (entry P k) a=some j from known,local_];rfl
  · rw [ite_eq_right present]
    cases known : decode P (entry P k) a with
    | none => rfl
    | some j => exact (present ((NativeOrdinaryAgendaTickets.subscribed P r k.val at_ a).mpr ⟨j,known⟩)).elim

theorem history (k : I) :
    (NativeOrdinaryTicketDispatch.stream P).filterMap (read P k)=List.range (NativeBranchPayments.count G (horizon P (entry P k))) := by
  unfold NativeOrdinaryTicketDispatch.stream
  rw [List.filterMap_flatMap]
  simp_rw [row P]
  have eq (xs : List A) : xs.flatMap (fun a => (decode P (entry P k) a).toList)=xs.filterMap (decode P (entry P k)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases found : decode P (entry P k) a <;> simp [found,ih]
  rw [eq]
  exact NativeOrdinaryAgendaTickets.chronological P (entry P k) (NativeOrdinaryDistributedAgenda.registered P k)

end UndirectedSSSP.NativeOrdinaryDistributedTickets
