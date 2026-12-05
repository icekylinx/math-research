import NativeOrdinaryReceiptBarrier
import NativeOrdinaryRetiringCalls

/-! The real cell requests carry their original opening and all local scalar receipts through the keyed ticket stream. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDispatchReceipt
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryWorldContinuations (Backed License)
open NativeOrdinaryDistributedAgenda (Runtime entry registered plans offsets)
open NativeOrdinaryOnlineService (Incoming)
set_option quotPrecheck false
set_option maxHeartbeats 550000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "C" => Fin (r.2.tail.length+1)
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "exec" => NativeOrdinaryPacketService.execute P r saved


local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)

def Eligible (j : Nat) (mem : Memo P r saved) :=
  NativeOrdinaryRetiringCalls.Eligible P r saved j mem ∧
    ∃lo,NativeOrdinaryReceiptBarrier.Bounded P r saved mem.1 lo (frame j).slice.lower mem.2.resident

theorem pivot (j : Nat) (range : NativeColdIntervals.Range H) (tags : Vector Bool (r.2.tail.length+1))
    (world : Shared P) (p : NativeColdPivot.Pivot (Fin n) H r.2.tail.length)
    (hit : ((d j).probe range tags world).2.2=some p) :
    Eligible P r saved j ((d j).start p) := by
  refine ⟨NativeOrdinaryRetiringCalls.pivot P r saved j range tags world p hit,p.key,?_⟩
  let f := frame j
  let phys := world.banks.read r.1
  change (NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child f range tags phys).pivot=some p at hit
  rw [NativeColdForce.chosen] at hit
  have covered : f.slice.Contains p.key := by
    cases normal : (NativeColdPivot.step (plan).slots (plan).gaps (plan).child f range tags phys).pivot with
    | some other =>
      obtain rfl := Option.some.inj (by simpa [normal] using hit : some other=some p)
      rw [NativeColdOrder.selected] at normal
      exact (NativeColdPivot.found (plan).slots (plan).child f range tags phys _ normal).2.2.2.1
    | none =>
      cases force : NativeColdForce.finalCell f with
      | false => simp [normal,force] at hit
      | true =>
        have actual : NativeColdForce.next (plan).slots #[] (plan).child f range tags phys=some p := by simpa [normal,force] using hit
        rw [(NativeColdForce.offered (plan).slots #[] (plan).child f range tags phys actual).1]
        simpa [NativeColdForce.finalCell] using force
  change NativeOrdinaryReceiptBarrier.Bounded P r saved p.index p.key (frame j).slice.lower
    (((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) p.index).openAt p.key).resident)
  rw [NativeOrdinaryOnlineService.direct_at]
  exact NativeOrdinaryReceiptBarrier.opened P r saved p.index j p.key covered

theorem advanced (j : Nat) (within : j<ticks) (mem : Memo P r saved) (st : Shared P) (old : Eligible P r saved j mem) :
    ∃lo,NativeOrdinaryReceiptBarrier.Bounded P r saved mem.1 lo (frame j).slice.rightCut.endpoint
      (((NativeOrdinaryCallbackRuntime.install P r saved mem.1).call j mem.2 st.mail).1.resident) := by
  obtain ⟨curr,lo,before⟩ := old
  let received := NativeOrdinaryMailbox.receive P r mem.1 st.mail.bank st.mail.law (frame j).slice.lower
  have paid : ∀z∈received,(frame j).slice.lower≤z.floor := by
    intro z listed
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp listed
    exact le_rfl
  refine ⟨lo,?_⟩
  rw [NativeOrdinaryCallbackRuntime.resumed]
  exact NativeOrdinaryReceiptBarrier.eligible P r saved mem.1 j within mem.2.resident received lo paid mem.2.valid curr before

theorem kept (j : Nat) (within : j<ticks) (idx : C) (mem : Memo P r saved) (st : Shared P)
    (next : Memo P r saved) (old : Eligible P r saved j mem) (stored : ((d j).visit idx mem st).2=some next) :
    Eligible P r saved (j+1) next := by
  refine ⟨NativeOrdinaryRetiringCalls.kept P r saved j within idx mem st next old.1 stored,?_⟩
  let task := NativeOrdinaryCallbackRuntime.install P r saved mem.1
  let out := task.call j mem.2 st.mail
  let raw := (NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) mem.1).call j mem.2 st.mail
  have actual : raw=out := by dsimp only [raw,out,task];rw [NativeOrdinaryOnlineService.direct_at]
  change (if raw.1.resident.cache.isSome then some (⟨mem.1,raw.1⟩ : Memo P r saved) else none)=some next at stored
  rw [actual] at stored
  split at stored
  next remains =>
    obtain rfl := Option.some.inj stored
    let received := NativeOrdinaryMailbox.receive P r mem.1 st.mail.bank st.mail.law (frame j).slice.lower
    have refined := NativeOrdinaryResumeExhaustion.call P r saved mem.1 j within mem.2.resident received mem.2.valid old.1
    have more : j+1<ticks := by
      by_contra! bad
      have last : j=ticks-1 := by omega
      have gone : out.1.resident.cache=none := by
        change ((task.call j mem.2 st.mail).1.resident).cache=none
        rw [NativeOrdinaryCallbackRuntime.resumed]
        exact refined.2.1 last
      rw [gone] at remains
      contradiction
    obtain ⟨lo,upper⟩ := advanced P r saved j within mem st old
    rw [NativeOrdinaryResumeExhaustion.nextEdge P r saved j more] at upper
    exact ⟨lo,upper⟩
  next => contradiction

theorem tick (j : Nat) (within : j<ticks) (cache : Cache P r saved) (world : Shared P)
    (back : Backed (Eligible P r saved j) cache.items) :
    Backed (Eligible P r saved (j+1)) (((op).tick j cache world).1.items) := by
  let start : NativeOrdinaryWorldSweep.Acc (Shared P) (Memo P r saved) H r.2.tail.length := ⟨world,cache.opened,[],0,0,0,0⟩
  exact NativeOrdinaryWorldContinuations.reverse (NativeOrdinarySelectedContinuations.swept (d j) _ _
    (pivot P r saved j) (kept P r saved j within) cache.items start back (fun _ _ h => by cases h))

local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "init" => NativeOrdinaryDistributedAgenda.initial P (plans P)
local notation "runOne" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "read_" => NativeOrdinaryDistributedTickets.read P
local notation "queue" => NativeOrdinaryTicketDispatch.stream P
local notation "exec_" => NativeOrdinaryDistributedHistory.execute P

def Current (past : List (A×Nat)) (st : Runtime P) := ∀k : I,
  Backed (Eligible P (entry P k) (registered P k) (past.filterMap (read_ k)).length) (st.caches.read k).items

theorem initial : Current P [] init := by
  intro k i mem found
  have cache : (init).caches.read k=((plans P).read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
  have built : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) :=
    NativeOrdinaryWorldBanks.prepared _ k
  rw [cache,built,NativeOrdinaryDistributedSweep.initial] at found
  simp only [NativeBranchPieceScan.fresh,List.mem_singleton] at found
  cases found


theorem next (seen rest : List (A×Nat)) (a : A) (t : Nat) (whole : seen++(a,t)::rest=queue) (st : Runtime P)
    (prev : Current P seen st) : Current P (seen++[(a,t)]) (runOne a t st) := by
  intro k
  rw [List.filterMap_append]
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  · rename_i valid
    let key : I := ⟨t,valid⟩
    by_cases same : key=k
    · obtain rfl := same
      have saved := NativeOrdinaryWorldBanks.written st.caches key
        (((plans P).read key).tick (a.val-(offsets P).get key) (st.caches.read key) st.shared).1
      have program : (plans P).read key=NativeOrdinaryDistributedSweep.compile P (entry P key) (registered P key) :=
        NativeOrdinaryWorldBanks.prepared _ key
      dsimp only
      rw [saved,program]
      have hit : [(a,t)].filterMap (read_ key)=[a.val-(offsets P).get key] := by simp [NativeOrdinaryDistributedTickets.read,key]
      rw [hit,List.length_append,List.length_singleton]
      obtain ⟨index,within⟩ := NativeOrdinaryRetiringCalls.ordinal P seen rest a key whole
      have input := prev key
      rw [index] at input ⊢
      exact tick P (entry P key) (registered P key) _ within _ _ input
    · have diff : t≠k.val := fun same_ => same (Fin.ext same_)
      dsimp only
      rw [NativeOrdinaryWorldBanks.other _ key k _ same]
      simpa only [List.filterMap_cons,NativeOrdinaryDistributedTickets.read,ite_eq_right diff,List.filterMap_nil,List.append_nil] using prev k
  · rename_i invalid
    have diff : t≠k.val := fun same => invalid (same.symm ▸ k.isLt)
    simpa [NativeOrdinaryDistributedTickets.read,diff] using prev k

theorem actual (past rest : List (A×Nat)) (whole : past++rest=queue) : Current P past (exec_ past) := by
  induction past using List.reverseRecOn generalizing rest with
  | nil => exact initial P
  | append_singleton past z ih =>
    obtain ⟨a,t⟩ := z
    have before : past++(a,t)::rest=queue := by simpa only [List.append_assoc,List.singleton_append] using whole
    have at_ := next P past rest a t before (exec_ past) (ih ((a,t)::rest) before)
    simpa only [NativeOrdinaryDistributedHistory.execute,List.foldl_append,List.foldl_cons,List.foldl_nil] using at_

theorem actualCall (taken rest : List (A×Nat)) (a : A) (k : I) (whole : taken++(a,k.val)::rest=queue) :
    let packet := entry P k
    let j := a.val-(offsets P).get k
    let st := NativeOrdinaryPublishedLabels.prefix_ P taken
    ∀c∈NativeOrdinaryPublishedLabels.calls P packet (registered P k) j (st.caches.read k) st.shared,
      let done_ := ((NativeOrdinaryCallbackRuntime.install P packet (registered P k) c.memo.1).call
        j c.memo.2 c.before.1.mail).1.resident
      ∃lo,NativeOrdinaryReceiptBarrier.Bounded P packet (registered P k) c.memo.1 lo
        (NativeOrdinaryExteriorHistory.frame P packet (registered P k) j).slice.rightCut.endpoint done_ := by
  let packet := entry P k
  let j := a.val-(offsets P).get k
  let st := NativeOrdinaryPublishedLabels.prefix_ P taken
  let outDriver := NativeOrdinaryOutputSweep.driver P packet (registered P k) j
  have valid := actual P taken ((a,k.val)::rest) whole k
  obtain ⟨idx,active⟩ := NativeOrdinaryRetiringCalls.ordinal P taken rest a k whole
  rw [idx,←NativeOrdinaryRetirementOrder.prefix P taken] at valid
  intro c present
  have old := NativeOrdinarySelectedContinuations.calls outDriver (Eligible P packet (registered P k) j)
    (fun r bits world p hit => pivot P packet (registered P k) j r bits world.1 p hit)
    (st.caches.read k).items ⟨st.shared,(st.caches.read k).opened,[],0,0,0,0⟩ valid c present
  exact advanced P packet (registered P k) j active c.memo c.before.1 old

end UndirectedSSSP.NativeOrdinaryDispatchReceipt
