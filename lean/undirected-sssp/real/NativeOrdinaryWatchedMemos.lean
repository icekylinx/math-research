import NativeOrdinaryWatchedAdmissions

/-! Follow an accepted letter through the actual per-atom hot cache. Each later
callback for that atom is a resume of a watched child. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWatchedMemos
open scoped BigOperators NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryOriginalBook (Book)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryWorldFunding (pending unused)
open NativeOrdinaryWorldSweep (Acc)
open NativeOrdinaryWorldCalls (Call)
open NativeOrdinaryWorldCallBudget (bill kept)
open NativeOrdinaryPublishedLabels (calls prefix_)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m h : Nat} (P : Input n m h)
local notation "W" => Shared P × Book P
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
variable (k : I)
local notation "r" => entry P k
local notation "known" => registered P k
local notation "C" => Fin (r.2.tail.length+1)
local notation "M" => Memo P r known
local notation "Call_" => Call W M r.2.tail.length
local notation "d" => NativeOrdinaryOutputSweep.driver P r known
local notation "prog" => NativeOrdinaryOutputSweep.compile P r known
local notation "tasks" => NativeOrdinaryOutputAgenda.plans P
local notation "step_" => NativeOrdinaryOutputAgenda.visit P tasks (offsets P)
local notation "agenda" => NativeOrdinaryTicketDispatch.stream P
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
variable (i : C)
local notation "unit_" => fun x : C => if x=i then 1 else 0
local notation "rate" => fun m : M => (unit_ m.1 : Nat)
local notation "balance" => NativeOrdinaryDistributedCallBounds.credit P r known unit_

open NativeOrdinaryWorldContinuations (Backed)
local notation "jOf" => fun (a : A) => a.val-(offsets P).get k
local notation "st" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r known
local notation "pool" => fun (past : List (A×Nat)) (a : A) => calls P r known (jOf a) ((st past).caches.read k) (st past).shared
local notation "child_" => NativeOrdinaryCallbackRuntime.install P r known

def Marked (y : Fin n) (m : M) := m.1=i→NativeOrdinaryWatchedAdmissions.Watch P r known m.1 y m.2.resident
def Returned (y : Fin n) (j : Nat) (c : Call_) := c.memo.1=i→NativeOrdinaryWatchedAdmissions.Watch P r known c.memo.1 y
  (((child_ c.memo.1).call j c.memo.2 c.before.1.mail).1.resident)

theorem only_ (past : List (A×Nat)) (a : A) (u v : Call_) (seen : u∈pool past a) (seen' : v∈pool past a)
    (target : u.memo.1=i) (target' : v.memo.1=i) : u=v := by
  have ledger := (NativeOrdinaryAtomRetirements.ledger P k i (jOf a) ((st past).caches.read k) (st past).shared).1
  have cap := NativeOrdinaryDistributedCallBounds.prefix_ P past k unit_
  rw [←NativeOrdinaryRetirementOrder.prefix P past] at cap
  have total : (∑c : C,unit_ c)=1 := by classical simp
  change balance ((st past).caches.read k)≤_ at cap
  rw [total] at cap
  have charge : bill rate (pool past a)≤1 := (Nat.le_add_right _ _).trans (ledger.le.trans cap)
  exact NativeOrdinaryResumedOrigins.unique i (fun c : Call_ => c.memo.1) (pool past a) u v seen seen' target target' charge

theorem storeAfter (y : Fin n) (j : Nat) (cache : Cache P r known) (w : W)
    (ok : ∀c∈calls P r known j cache w,Returned P k i y j c) :
    Backed (Marked P k i y) (((prog).tick j cache w).1.items) := by
  let start : Acc W M (NativeBranchPieceAccess.height P (r).1) (r).2.tail.length := ⟨w,cache.opened,[],0,0,0,0⟩
  let done_ := NativeOrdinaryWorldSweep.sweep (d j) cache.items start
  intro idx m held
  change NativeColdOrder.Item.hot idx m∈done_.reverse.reverse at held
  obtain ⟨c,observed,back⟩ := NativeOrdinarySeenSamples.source (d j) cache.items start rfl idx m (List.mem_reverse.mp held)
  have observed_ := ok c observed
  let task := NativeOrdinaryOnlineService.direct child_
  let result := ((child_ c.memo.1).call j c.memo.2 c.before.1.mail).1
  let raw := ((task c.memo.1).call j c.memo.2 c.before.1.mail).1
  have genuine : raw=result := by dsimp only [raw,task,result];rw [NativeOrdinaryOnlineService.direct_at]
  change (if raw.resident.cache.isSome then some (⟨c.memo.1,raw⟩ : M) else none)=some m at back
  rw [genuine] at back
  split at back
  · obtain rfl := Option.some.inj back
    exact observed_
  · contradiction

theorem warmRead (past : List (A×Nat)) (a : A) (y : Fin n)
    (on : ((st past).caches.read k).opened.get i=true)
    (cached : Backed (Marked P k i y) ((st past).caches.read k).items) :
    ∀c∈pool past a,Marked P k i y c.memo := by
  let j := jOf a
  let t := st past
  let s : Acc W M (NativeBranchPieceAccess.height P (r).1) (r).2.tail.length :=
    ⟨t.shared,(t.caches.read k).opened,[],0,0,0,0⟩
  have physical := NativeOrdinaryDistributedProbeLedger.valid P r known j
  have valid : NativeOrdinaryWorldProbes.Valid (d j) := ⟨fun range bits w p => physical.position range bits w.1 p,
    fun range bits w => physical.flags range bits w.1⟩
  exact NativeOrdinaryResumedOrigins.old (d j) (fun m : M => m.1) (fun _ => rfl) valid i
    (t.caches.read k).items s on (fun m : M => NativeOrdinaryWatchedAdmissions.Watch P r known m.1 y m.2.resident) cached

theorem currentRequest (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=agenda) :
    ∀c∈pool past a,NativeOrdinaryDispatchReceipt.Eligible P r known (jOf a) c.memo := by
  let j := jOf a
  let t := st past
  have prev := NativeOrdinaryDispatchReceipt.actual P past ((a,k.val)::rest) whole k
  have idx := (NativeOrdinaryRetiringCalls.ordinal P past rest a k whole).1
  rw [idx,←NativeOrdinaryRetirementOrder.prefix P past] at prev
  exact NativeOrdinarySelectedContinuations.calls (d j) (NativeOrdinaryDispatchReceipt.Eligible P r known j)
    (fun area bits w p hit => NativeOrdinaryDispatchReceipt.pivot P r known j area bits w.1 p hit)
    (t.caches.read k).items ⟨t.shared,(t.caches.read k).opened,[],0,0,0,0⟩ prev

theorem pricedPrevious (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=agenda) :
    ∀c∈pool past a,NativeOrdinaryWarmOpenings.AtMost P r known (jOf a)
      (((jOf a+1:Nat):ℝ)*(NativeBranchPieceScan.compile P r known).width) c.memo := by
  let j := jOf a
  let t := st past
  let width := (NativeBranchPieceScan.compile P r known).width
  have valid := NativeOrdinaryWarmOpenings.actual P past ((a,k.val)::rest) ticket k
  have idx := (NativeOrdinaryRetiringCalls.ordinal P past rest a k ticket).1
  rw [idx,←NativeOrdinaryRetirementOrder.prefix P past] at valid
  have back : Backed (NativeOrdinaryWarmOpenings.AtMost P r known j (((j+1:Nat):ℝ)*width)) (t.caches.read k).items := by
    intro idx m found
    obtain ⟨request,lo,price,bound⟩ := valid idx m found
    have le : (j:ℝ)≤((j+1:Nat):ℝ) := by exact_mod_cast Nat.le_succ j
    exact ⟨request,lo,price.trans (mul_le_mul_of_nonneg_right le (NativeBranchPieceScan.compile P r known).positive.le),bound⟩
  exact NativeOrdinarySelectedContinuations.calls (d j) _
    (fun area bits w p hit => NativeOrdinaryWarmOpenings.pivot P r known j area bits w.1 p hit)
    (t.caches.read k).items ⟨t.shared,(t.caches.read k).opened,[],0,0,0,0⟩ back

theorem accepted (past rest : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::rest=agenda)
    (letter : NativeOrdinaryMailbox.Deposit P)
    (owner : NativeBranchDispatch.atom P letter.head=NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i))
    (tight : letter.price=NativeBranchDispatch.distance P letter.head)
    (before : (((jOf a+1:Nat):ℝ)*(NativeBranchPieceScan.compile P r known).width)≤(NativeBranchDispatch.distance P letter.head:ℝ))
    (c : Call_) (called : c∈pool past a) (waiting : NativeOrdinaryPendingDeposits.Waiting P letter c.before.1.mail.bank) :
    Returned P k i letter.head (jOf a) c := by
  intro same
  obtain ⟨request,lo,price,barrier⟩ := pricedPrevious P k past rest a ticket c called
  have start := NativeOrdinaryRetainedInbox.current P past
  have valid := NativeOrdinaryResidentCarry.observed P k (jOf a) ((st past).caches.read k)
    (st past).shared (start.2 k) start.1 c called
  have unseen := NativeOrdinaryBeforeTicket.actual P past rest a k ticket c called
  have mono : (jOf a:ℝ)≤((jOf a+1:Nat):ℝ) := by exact_mod_cast Nat.le_succ (jOf a)
  have paid := (mul_le_mul_of_nonneg_right mono (NativeBranchPieceScan.compile P r known).positive.le).trans before
  have own : NativeBranchDispatch.atom P letter.head=NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get c.memo.1) := by
    rw [same];exact owner
  exact NativeOrdinaryWatchedAdmissions.first P r known c.memo.1 (jOf a)
    (NativeOrdinaryRetiringCalls.ordinal P past rest a k ticket).2 c.memo.2 c.before.1.mail letter own tight paid waiting
    request lo (price.trans before) barrier valid.1 unseen

theorem pass (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=agenda) (y : Fin n)
    (on : ((st past).caches.read k).opened.get i=true)
    (cached : Backed (Marked P k i y) ((st past).caches.read k).items) :
    ∀c∈pool past a,Returned P k i y (jOf a) c := by
  intro c seen who
  have watch := warmRead P k i past a y on cached c seen who
  obtain ⟨request,lo,bound⟩ := currentRequest P k past rest a whole c seen
  exact NativeOrdinaryWatchedAdmissions.retain P r known c.memo.1 (jOf a)
    (NativeOrdinaryRetiringCalls.ordinal P past rest a k whole).2 c.memo.2 c.before.1.mail y watch request lo bound

end UndirectedSSSP.NativeOrdinaryWatchedMemos
