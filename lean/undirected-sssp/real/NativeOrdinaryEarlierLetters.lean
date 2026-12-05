import NativeOrdinaryWatchedMemos

/-! A tight letter consumed on an earlier ticket is published on its distance
ticket even when other roots run between those two callbacks. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryEarlierLetters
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

open NativeOrdinaryWatchedMemos (Marked Returned)
local notation "safe" => fun (y : Fin n) (past : List (A×Nat)) => Backed (Marked P k i y) ((st past).caches.read k).items

theorem next (past : List (A×Nat)) (a : A) (y : Fin n)
    (paid : ∀c∈pool past a,Returned P k i y (jOf a) c) : safe y (past++[(a,k.val)]) := by
  have split_ : st (past++[(a,k.val)])=step_ a k.val (st past) := by simp [prefix_,List.foldl_append]
  dsimp only
  rw [split_]
  dsimp only [NativeOrdinaryOutputAgenda.visit,dite_eq_left k.isLt]
  rw [NativeOrdinaryWorldBanks.written,show (tasks).read k=prog from NativeOrdinaryWorldBanks.prepared _ k]
  exact NativeOrdinaryWatchedMemos.storeAfter P k i y (jOf a) _ _ paid

theorem skip (past : List (A×Nat)) (a : A) (t : Nat) (other : t≠k.val) (y : Fin n) (prior : safe y past) :
    safe y (past++[(a,t)]) := by
  have split_ : st (past++[(a,t)])=step_ a t (st past) := by simp [prefix_,List.foldl_append]
  dsimp only
  rw [split_]
  unfold NativeOrdinaryOutputAgenda.visit
  split
  next in_ =>
    let l : I := ⟨t,in_⟩
    have distinct : l≠k := fun eq => other (congrArg Fin.val eq)
    dsimp only
    rw [NativeOrdinaryWorldBanks.other _ l k _ distinct]
    exact prior
  next => exact prior

theorem across (past middle rest : List (A×Nat)) (a : A)
    (stream_ : (past++(a,k.val)::middle)++rest=agenda) (y : Fin n) (first_ : Call_)
    (called : first_∈pool past a) (own : first_.memo.1=i)
    (capture : Returned P k i y (jOf a) first_) :
    safe y (past++(a,k.val)::middle) := by
  induction middle using List.reverseRecOn generalizing rest with
  | nil =>
    apply next P k i past a y
    intro c mem same
    have eq := NativeOrdinaryWatchedMemos.only_ P k i past a c first_ mem called same own
    subst c;exact capture own
  | append_singleton xs z ih =>
    obtain ⟨b,t⟩ := z
    let begin_ := past++(a,k.val)::xs
    have extend : past++(a,k.val)::(xs++[(b,t)])=begin_++[(b,t)] := by simp [begin_,List.append_assoc]
    rw [extend] at stream_ ⊢
    have whole : begin_++(b,t)::rest=agenda := by simpa only [List.append_assoc,List.singleton_append] using stream_
    have prior := ih ((b,t)::rest) whole
    by_cases home : t=k.val
    · subst t
      have opened := NativeOrdinaryCalledMasks.holds P k past xs a first_ called
      rw [own] at opened
      exact next P k i begin_ b y (NativeOrdinaryWatchedMemos.pass P k i begin_ rest b whole y opened prior)
    · exact skip P k i begin_ b t home y prior

theorem seen (past middle rest : List (A×Nat)) (a b : A)
    (stream_ : (past++(a,k.val)::middle)++(b,k.val)::rest=agenda)
    (y : Fin n) (owner : NativeBranchDispatch.atom P y=NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i))
    (due : (frame (jOf b)).slice.Contains (NativeBranchDispatch.distance P y:ℝ))
    (first_ : Call_) (called : first_∈pool past a) (who : first_.memo.1=i)
    (capture : Returned P k i y (jOf a) first_)
    (now : Call_) (current : now∈pool (past++(a,k.val)::middle) b) (same : now.memo.1=i) :
    NativeOrdinaryPublishedLabels.Seen P y (NativeBranchDispatch.distance P y) := by
  let prefixNow := past++(a,k.val)::middle
  have cached := across P k i past middle ((b,k.val)::rest) a stream_ y first_ called who capture
  have on := NativeOrdinaryCalledMasks.holds P k past middle a first_ called
  rw [who] at on
  have holds := NativeOrdinaryWatchedMemos.pass P k i prefixNow rest b stream_ y on cached now current same
  obtain ⟨request,low,bounded⟩ := NativeOrdinaryWatchedMemos.currentRequest P k prefixNow rest b stream_ now current
  let q_ := st prefixNow
  let j := jOf b
  have kept := NativeOrdinaryRetainedInbox.current P prefixNow
  have prior := NativeOrdinaryResidentCarry.observed P k j (q_.caches.read k) q_.shared (kept.2 k) kept.1 now current
  have earlier := NativeOrdinaryBeforeTicket.actual P prefixNow rest b k stream_ now current
  have belongs : NativeBranchDispatch.atom P y=NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get now.memo.1) := by
    rw [same];exact owner
  exact ⟨prefixNow,b,k,rest,stream_,now,current,NativeOrdinaryWatchedAdmissions.recorded P r known now.memo.1 j
    (NativeOrdinaryRetiringCalls.ordinal P prefixNow rest b k stream_).2 now.memo.2 now.before.1.mail y belongs due prior.1
    earlier request low bounded holds⟩

end UndirectedSSSP.NativeOrdinaryEarlierLetters
