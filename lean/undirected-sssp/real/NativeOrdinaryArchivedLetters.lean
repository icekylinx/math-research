import NativeOrdinaryEarlierLetters
import NativeOrdinaryLightWords

/-! The single retiring archive of a destination atom retains every tight
letter it consumed. Its inward source is therefore available to actual
within-atom tight-wire propagation. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryArchivedLetters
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

private theorem compare {X Y : Type} (filter_ : X→Option Y) (xs ys : List X) (a b : X) (tail rest : List X)
    (whole : xs++a::tail=ys++b::rest) (active : (filter_ b).isSome=true)
    (ordered : (xs.filterMap filter_).length≤(ys.filterMap filter_).length) :
    (xs=ys ∧ a=b) ∨ ∃mid,ys=xs++a::mid := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inl ⟨rfl,(List.cons.inj whole).1⟩
    | cons x ys =>
      have eq := (List.cons.inj whole).1
      exact .inr ⟨ys,congrArg (fun z => z::ys) eq.symm⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      have eq := (List.cons.inj whole).1
      subst x
      cases observed : filter_ b with
      | none => simp [observed] at active
      | some v => simp [List.filterMap_cons,observed] at ordered
    | cons z zs =>
      obtain ⟨rfl,remain⟩ := List.cons.inj whole
      have shorter : (xs.filterMap filter_).length≤(zs.filterMap filter_).length := by
        cases found : filter_ x <;> simpa [List.filterMap_cons,found] using ordered
      rcases ih zs remain shorter with ⟨eqRow,eqEvent⟩|⟨mid,eq⟩
      · exact .inl ⟨congrArg (List.cons x) eqRow,eqEvent⟩
      · exact .inr ⟨mid,congrArg (List.cons x) eq⟩

theorem watched (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=agenda)
    (y : Fin n) (owner : NativeBranchDispatch.atom P y=NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i))
    (low : (jOf a:ℝ)*(NativeBranchPieceScan.compile P r known).width≤(NativeBranchDispatch.distance P y:ℝ))
    (c : Call_) (logged : c∈pool past a) (same : c.memo.1=i) (capture : Returned P k i y (jOf a) c)
    (book : NativeOrdinaryRetiredArchive.Archive P k i) :
    NativeOrdinaryWatchedAdmissions.Watch P r known i y book.resident := by
  obtain ⟨endAt,b,rest,whole,finished,listed,named,returned⟩ := book.observed
  revert same capture
  subst i
  intro same capture
  have eqState := eq_of_heq returned
  have gone := book.closed
  rw [←eqState] at gone
  have limit := NativeOrdinaryDueAdmissions.closure P k endAt rest b whole finished.memo.1 y owner
    ⟨finished,listed,rfl,gone⟩
  have order : jOf a≤jOf b := by
    by_contra! reverse
    have step : (jOf b:ℝ)+1≤(jOf a:ℝ) := by exact_mod_cast reverse
    have exceeds := mul_le_mul_of_nonneg_right step (NativeBranchPieceScan.compile P r known).positive.le
    rw [add_mul,one_mul] at exceeds
    exact limit.not_ge (exceeds.trans low)
  let filter_ := NativeOrdinaryDistributedTickets.read P k
  have counts : (past.filterMap filter_).length≤(endAt.filterMap filter_).length := by
    rw [(NativeOrdinaryRetiringCalls.ordinal P past tail a k ticket).1,(NativeOrdinaryRetiringCalls.ordinal P endAt rest b k whole).1]
    exact order
  have active : (filter_ (b,k.val)).isSome=true := by simp [filter_,NativeOrdinaryDistributedTickets.read]
  rw [←eqState]
  rcases compare filter_ past endAt (a,k.val) (b,k.val) tail rest (ticket.trans whole.symm) active counts with eq|⟨mid,after_⟩
  · obtain ⟨joined,both⟩ := eq
    subst endAt
    have ab : a=b := congrArg Prod.fst both
    subst b
    have identical := NativeOrdinaryWatchedMemos.only_ P k finished.memo.1 past a c finished logged listed same rfl
    subst c
    exact capture rfl
  · subst endAt
    have held := NativeOrdinaryEarlierLetters.across P k finished.memo.1 past mid ((b,k.val)::rest) a whole y c logged same capture
    have opened := NativeOrdinaryCalledMasks.holds P k past mid a c logged
    rw [same] at opened
    exact NativeOrdinaryWatchedMemos.pass P k finished.memo.1 _ rest b whole y opened held finished listed rfl

theorem reached (past tail : List (A×Nat)) (a : A) (ticket : past++(a,k.val)::tail=agenda)
    (y : Fin n) (owner : NativeBranchDispatch.atom P y=NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i))
    (low : (jOf a:ℝ)*(NativeBranchPieceScan.compile P r known).width≤(NativeBranchDispatch.distance P y:ℝ))
    (c : Call_) (logged : c∈pool past a) (same : c.memo.1=i) (capture : Returned P k i y (jOf a) c)
    (book : NativeOrdinaryRetiredArchive.Archive P k i) :
    NativeOrdinaryLightWords.Reached P k i book (LocalCopies.native
      (NativeBranchAtomPrograms.index P (NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i)) y) .inward) := by
  let part := NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i)
  let cp := LocalCopies.native (NativeBranchAtomPrograms.index P part y) .inward
  let target := NativeSubatomBusinessRows.handle (NativeBranchLightGraph.input P part) (NativeBranchLightGraph.connected P part)
    (NativeBranchAtomPrograms.start P part) 0 cp
  have watch := watched P k i past tail a ticket y owner low c logged same capture book
  have certified := NativeOrdinaryRetainedInbox.archive P k i book
  have price := NativeOrdinaryDueAdmissions.price P r i y owner
  obtain ⟨e,mem,who⟩ := book.complete target
  obtain ⟨time,direct⟩ := watch.1.2.2 e mem who (Nat.zero_le _)
  obtain ⟨value,recorded,upper⟩ := direct
  have exact_ := (NativeBranchDispatch.exact P _).2 _ ((certified.1.2.actual e mem).2.2.2.2.1 target value recorded)
  rw [price] at exact_
  refine ⟨e,mem,who,?_,?_,?_⟩
  · rw [who,price];exact watch.2 _
  · rw [who,price];exact time
  · rw [who,price,←le_antisymm upper exact_];exact recorded

end UndirectedSSSP.NativeOrdinaryArchivedLetters
