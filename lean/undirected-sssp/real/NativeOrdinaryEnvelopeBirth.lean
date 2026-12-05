import NativeOrdinaryArchivedLetters
import NativeOrdinaryDepositFunding

/-! Locate the tight letter which launches a watched inward copy on the true
schedule. Its earlier consumer and due consumer use the same installed atom. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryEnvelopeBirth
open scoped NNReal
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

open NativeOrdinaryMailAgenda (Event events segment owner before issued)
local notation "j" => fun (a : A) (k : I) => a.val-(offsets P).get k
local notation "step" => NativeOrdinaryOutputAgenda.visit P (NativeOrdinaryOutputAgenda.plans P) (offsets P)
local notation "st" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "called" => fun (a : A) (k : I) (s : Runtime P) => NativeOrdinaryPublishedLabels.calls P
  (r k) (ok k) (j a k) (s.caches.read k) s.shared

local notation "kid" => fun (k : I) => Fin ((r k).2.tail.length+1)
local notation "rep" => fun (k : I) (i : kid k) => (NativeBranchPieceChildren.anchors P (r k)).get i
local notation "width" => fun (k : I) => (NativeBranchPieceScan.compile P (r k) (ok k)).width
local notation "frame" => fun (k : I) => NativeOrdinaryExteriorHistory.frame P (r k) (ok k)
local notation "dist" => NativeBranchDispatch.distance P
local notation "stream" => NativeOrdinaryTicketDispatch.stream P
local notation "raw" => NativeOrdinaryDistributedHistory.execute P

def Captured (k : I) (i : kid k) (y : Fin n) : Prop :=
  ∃(past : List (A×Nat)) (a : A) (tail : List (A×Nat)),past++(a,k.val)::tail=stream ∧
    (j a k:ℝ)*width k≤(dist y:ℝ) ∧ ∃c∈called a k (st past),c.memo.1=i ∧
      NativeOrdinaryWatchedMemos.Returned P k i y (j a k) c

theorem early (past mid rest : List (A×Nat)) (a b : A) (k : I) (i : kid k)
    (ticket : (past++(a,k.val)::mid)++(b,k.val)::rest=stream)
    (letter : Deposit P) (own : atom P letter.head=atom P (rep k i)) (tight : letter.price=dist letter.head)
    (due : (frame k (j b k)).slice.Contains (dist letter.head:ℝ)) (c : C k)
    (logged : c∈called a k (st past)) (who : c.memo.1=i) (held : Waiting P letter c.before.1.mail.bank) :
    Captured P k i letter.head := by
  let later := mid++(b,k.val)::rest
  have first : past++(a,k.val)::later=stream := by simpa only [later,List.append_assoc,List.cons_append] using ticket
  let f := NativeOrdinaryDistributedTickets.read P k
  have begin_ := (NativeOrdinaryRetiringCalls.ordinal P past later a k first).1
  have finish := (NativeOrdinaryRetiringCalls.ordinal P (past++(a,k.val)::mid) rest b k ticket).1
  have yes : f (a,k.val)=some (j a k) := by simp [f,NativeOrdinaryDistributedTickets.read]
  change (past.filterMap f).length=j a k at begin_
  change ((past++(a,k.val)::mid).filterMap f).length=j b k at finish
  rw [List.filterMap_append,List.filterMap_cons,yes] at finish
  simp only [List.length_append,List.length_cons] at finish
  have count : j a k+1≤j b k := by omega
  have stop : (((j a k+1:Nat):ℝ)*width k)≤(dist letter.head:ℝ) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (NativeBranchPieceScan.compile P (r k) (ok k)).positive.le).trans
      ((NativeBranchPieceScan.contains _ _ _).mp due).1
  have lower : (j a k:ℝ)≤((j a k+1:Nat):ℝ) := by exact_mod_cast Nat.le_succ (j a k)
  exact ⟨past,a,later,first,(mul_le_mul_of_nonneg_right lower (NativeBranchPieceScan.compile P (r k) (ok k)).positive.le).trans stop,
    c,logged,who,NativeOrdinaryWatchedMemos.accepted P k i past later a first letter own tight stop c logged held⟩

theorem today (past rest : List (A×Nat)) (b : A) (k : I) (i : kid k) (ticket : past++(b,k.val)::rest=stream)
    (letter : Deposit P) (own : atom P letter.head=atom P (rep k i)) (tight : letter.price=dist letter.head)
    (listed : letter.head∈NativeBranchPieceCalendars.sites P (r k))
    (due : (frame k (j b k)).slice.Contains (dist letter.head:ℝ))
    (funded : ((raw past).shared.banks.read (r k).1).store.machine.key letter.head≤(dist letter.head:ℝ))
    (c : C k) (logged : c∈called b k (st past)) (who : c.memo.1=i) (held : Waiting P letter c.before.1.mail.bank) :
    Captured P k i letter.head := by
  obtain ⟨request,lo,price,barrier⟩ := NativeOrdinaryPricedAdmissions.actual P k past rest b ticket i letter.head own listed due funded c logged who
  have before := NativeOrdinaryBeforeTicket.actual P past rest b k ticket c logged
  have cur := NativeOrdinaryRetainedInbox.current P past
  have live := NativeOrdinaryResidentCarry.observed P k (j b k) ((st past).caches.read k) (st past).shared (cur.2 k) cur.1 c logged
  have low := ((NativeBranchPieceScan.contains _ _ _).mp due).1
  have belongs : atom P letter.head=atom P (rep k c.memo.1) := by rw [who];exact own
  exact ⟨past,b,rest,ticket,low,c,logged,who,fun _ => NativeOrdinaryWatchedAdmissions.first P (r k) (ok k) c.memo.1
    (j b k) (NativeOrdinaryRetiringCalls.ordinal P past rest b k ticket).2 c.memo.2 c.before.1.mail letter belongs tight low held
    request lo price barrier live.1 before⟩

theorem located (begin_ xs rest : List (A×Nat)) (b : A) (k : I) (i : kid k)
    (ticket : (begin_++xs)++(b,k.val)::rest=stream) (letter : Deposit P) (own : atom P letter.head=atom P (rep k i))
    (tight : letter.price=dist letter.head) (listed : letter.head∈NativeBranchPieceCalendars.sites P (r k))
    (due : (frame k (j b k)).slice.Contains (dist letter.head:ℝ))
    (funded : ((raw (begin_++xs)).shared.banks.read (r k).1).store.machine.key letter.head≤(dist letter.head:ℝ))
    (e : Event P) (logged : e∈segment P (xs++[(b,k.val)]) (st begin_))
    (belongs : owner P e=atom P letter.head) (held : Waiting P letter (before P e)) :
    Captured P k i letter.head := by
  rw [NativeOrdinaryMailPositions.joined] at logged
  rcases List.mem_append.mp logged with old|last
  · obtain ⟨l,u,split,call⟩ := NativeOrdinaryMailPositions.placed P begin_ xs e old
    rcases e with ⟨a,idx,c⟩
    have eq := NativeOrdinaryMailOwners.packet P idx k c.memo.1 i (belongs.trans own)
    subst idx
    have kidEq := NativeOrdinaryMailOwners.child P k c.memo.1 i (belongs.trans own)
    have whole : ((begin_++l)++(a,k.val)::u)++(b,k.val)::rest=stream := by
      simpa only [split,List.append_assoc] using ticket
    exact early P (begin_++l) u rest a b k i whole letter own tight due c call kidEq held
  · let current := st (begin_++xs)
    have state : (xs.foldl (fun st z => step z.1 z.2 st) (st begin_))=current := by
      simp [current,NativeOrdinaryPublishedLabels.prefix_,List.foldl_append]
    rw [state] at last
    change e∈events P b k.val current++[] at last
    rw [List.append_nil,events,dif_pos k.isLt] at last
    obtain ⟨c,selected,rfl⟩ := List.mem_map.mp last
    have kidEq := NativeOrdinaryMailOwners.child P k c.memo.1 i (belongs.trans own)
    exact today P _ rest b k i ticket letter own tight listed due funded c selected kidEq held

end UndirectedSSSP.NativeOrdinaryEnvelopeBirth
