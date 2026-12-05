import NativeOrdinaryReceiptTransit
import NativeOrdinaryPublishedLabels

/-! Put the concrete heterogeneous callbacks of consecutive exterior tickets in one chronological receive-bank trace. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryMailAgenda
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryDistributedSweep (Shared Memo)
open NativeOrdinaryOriginalBook (Book)
open NativeOrdinaryOutputAgenda (Runtime)
open NativeOrdinaryMailbox (Bank Deposit)
open NativeOrdinaryMailboxTrace (Trace)
open NativeOrdinaryPendingDeposits (Waiting)
open NativeBranchDispatch (atom)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h)
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "W" => Shared P×Book P
local notation "r" => entry P
local notation "ok" => registered P
local notation "C" => fun k : I => NativeOrdinaryWorldCalls.Call W (Memo P (r k) (ok k)) (r k).2.tail.length

structure PacketEvent (TicketIndex PacketIndex : Type) (Callback : PacketIndex → Type) where
  ticket : TicketIndex
  packet : PacketIndex
  call : Callback packet

abbrev Event := PacketEvent A I C

local notation "j" => fun (a : A) (k : I) => a.val-(offsets P).get k
local notation "d" => fun k : I => NativeOrdinaryOutputSweep.driver P (r k) (ok k)
local notation "bank_" => fun (w : W) => w.1.mail.bank
local notation "step" => NativeOrdinaryOutputAgenda.visit P (NativeOrdinaryOutputAgenda.plans P) (offsets P)

def before (e : Event P) : Bank P := bank_ e.call.before
def after_ (e : Event P) : Bank P := bank_ (((d e.packet (j e.ticket e.packet)).visit e.call.index e.call.memo e.call.before).1)
def owner (e : Event P) := atom P ((NativeBranchPieceChildren.anchors P (r e.packet)).get e.call.memo.1)
def issued (e : Event P) := ((NativeOrdinaryCallbackRuntime.install P (r e.packet) (ok e.packet) e.call.memo.1).call
  (j e.ticket e.packet) e.call.memo.2 e.call.before.1.mail).2.2

private theorem mapped {B E F : Type} {b a : E→B} {b' a' : F→B} {x y : B} {es : List E}
    (t : Trace b a x es y) (f : E→F) (pre : ∀e,b' (f e)=b e) (post : ∀e,a' (f e)=a e) :
    Trace b' a' x (es.map f) y := by
  induction t with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [List.map_cons,←pre e]
    apply Trace.cons
    rw [post]
    exact ih

local notation "trace" => Trace (before P) (after_ P)

def events (a : A) (t : Nat) (s : Runtime P) : List (Event P) :=
  if inside : t<(rows P).length then
    let k : I := ⟨t,inside⟩
    (NativeOrdinaryReceiptTransit.calls P (r k) (ok k) (j a k) (s.caches.read k) s.shared).map (PacketEvent.mk a k)
  else []

theorem tick (a : A) (t : Nat) (s : Runtime P) :
    trace (bank_ s.shared) (events P a t s) (bank_ (step a t s).shared) := by
  by_cases inside : t<(rows P).length
  · let k : I := ⟨t,inside⟩
    have found : (NativeOrdinaryOutputAgenda.plans P).read k=NativeOrdinaryOutputSweep.compile P (r k) (ok k) :=
      NativeOrdinaryWorldBanks.prepared _ k
    simp only [events,NativeOrdinaryOutputAgenda.visit,dite_eq_left inside]
    change trace _ _ (bank_ (((NativeOrdinaryOutputAgenda.plans P).read k).tick (j a k) (s.caches.read k) s.shared).2)
    rw [found]
    exact mapped (NativeOrdinaryReceiptTransit.chain P (r k) (ok k) (j a k) (s.caches.read k) s.shared)
      (PacketEvent.mk a k) (fun _ => rfl) (fun _ => rfl)
  · simp only [events,NativeOrdinaryOutputAgenda.visit,dite_eq_right inside]
    exact .nil _

def segment : List (A×Nat)→Runtime P→List (Event P)
  | [],_ => []
  | (a,t)::xs,s => events P a t s++segment xs (step a t s)

theorem run (xs : List (A×Nat)) (s : Runtime P) :
    trace (bank_ s.shared) (segment P xs s) (bank_ (xs.foldl (fun st z => step z.1 z.2 st) s).shared) := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons x xs ih =>
    obtain ⟨a,t⟩ := x
    exact NativeOrdinaryMailboxTrace.append (tick P a t s) (ih _)

theorem received {start stop : Bank P} {es : List (Event P)} (tr : trace start es stop) (letter : Deposit P)
    (pending : Waiting P letter start) :
    Waiting P letter stop ∨ ∃ls e rs, es=ls++e::rs ∧ owner P e=atom P letter.head ∧
      Waiting P letter (before P e) ∧ ∀c∈ls,owner P c≠atom P letter.head := by
  apply NativeOrdinaryMailboxTrace.first tr (Waiting P letter) (fun c => owner P c=atom P letter.head) _ pending
  intro e held other
  exact NativeOrdinaryPendingDeposits.next P letter (r e.packet) (ok e.packet) (j e.ticket e.packet) e.call.index e.call.memo e.call.before
    (.inl ⟨held,other⟩)

theorem transfer {start stop : Bank P} {es : List (Event P)} (tr : trace start es stop) (letter : Deposit P)
    (old : List (Event P)) (e : Event P) (rest : List (Event P)) (eq : es=old++e::rest) (paid : letter∈issued P e) :
    Waiting P letter stop ∨ ∃ls c rs, rest=ls++c::rs ∧ owner P c=atom P letter.head ∧
      Waiting P letter (before P c) ∧ ∀b∈ls,owner P b≠atom P letter.head := by
  rw [eq] at tr
  exact received P (NativeOrdinaryMailboxTrace.suffix old e rest tr) letter
    (NativeOrdinaryPendingDeposits.next P letter (r e.packet) (ok e.packet) _ e.call.index e.call.memo e.call.before (.inr paid))

theorem acceptedBy {start stop : Bank P} {es : List (Event P)} (tr : trace start es stop) (letter : Deposit P)
    (past : List (Event P)) (emitter : Event P) (between : List (Event P)) (receiver : Event P) (rest : List (Event P))
    (order : es=past++emitter::(between++receiver::rest)) (sent : letter∈issued P emitter)
    (due : owner P receiver=atom P letter.head) :
    ∃ls c rs,between++[receiver]=ls++c::rs ∧ owner P c=atom P letter.head ∧
      Waiting P letter (before P c) ∧ ∀b∈ls,owner P b≠atom P letter.head := by
  rw [order] at tr
  have suffix_ := NativeOrdinaryMailboxTrace.suffix past emitter _ tr
  apply NativeOrdinaryMailboxTrace.byReceiver suffix_ (Waiting P letter) (fun c => owner P c=atom P letter.head) _ _ due
  · intro e held other
    exact NativeOrdinaryPendingDeposits.next P letter (r e.packet) (ok e.packet) _ e.call.index e.call.memo e.call.before
      (.inl ⟨held,other⟩)
  · exact NativeOrdinaryPendingDeposits.next P letter (r emitter.packet) (ok emitter.packet) (j emitter.ticket emitter.packet)
      emitter.call.index emitter.call.memo emitter.call.before (.inr sent)

end UndirectedSSSP.NativeOrdinaryMailAgenda
