import NativeOrdinaryResumeExhaustion
import NativeOrdinarySelectedContinuations
import NativeOrdinaryRetirementOrder

/-! Each ordinary memo receives its next actual packet cell. A surviving
checkpoint still has the previous right endpoint, and a retiring invocation
contains a real read of every handle of its clipped program. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryRetiringCalls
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

def Eligible (j : Nat) (mem : Memo P r saved) := NativeOrdinaryResumeExhaustion.Eligible P r saved mem.1 j mem.2.resident

theorem pivot (j : Nat) (range : NativeColdIntervals.Range H) (tags : Vector Bool (r.2.tail.length+1))
    (world : Shared P) (p : NativeColdPivot.Pivot (Fin n) H r.2.tail.length)
    (hit : ((d j).probe range tags world).2.2=some p) :
    Eligible P r saved j ((d j).start p) := by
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
  change NativeOrdinaryResumeExhaustion.Eligible P r saved p.index j
    (((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) p.index).openAt p.key).resident)
  rw [NativeOrdinaryOnlineService.direct_at]
  exact NativeOrdinaryResumeExhaustion.opening P r saved p.index j p.key covered

theorem kept (j : Nat) (within : j<ticks) (idx : C) (mem : Memo P r saved) (st : Shared P)
    (next : Memo P r saved) (old : Eligible P r saved j mem) (stored : ((d j).visit idx mem st).2=some next) :
    Eligible P r saved (j+1) next := by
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
    have refined := NativeOrdinaryResumeExhaustion.call P r saved mem.1 j within mem.2.resident received mem.2.valid old
    exact refined.2.2 remains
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

theorem ordinal (past rest : List (A×Nat)) (a : A) (k : I) (whole : past++(a,k.val)::rest=queue) :
    let j := a.val-(offsets P).get k
    (past.filterMap (read_ k)).length=j ∧ j<NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k)) := by
  let j := a.val-(offsets P).get k
  let seen := past.filterMap (read_ k)
  let later := rest.filterMap (read_ k)
  let n := NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k))
  have eq : seen++j::later=List.range n := by
    rw [←NativeOrdinaryDistributedTickets.history P k,←whole,List.filterMap_append,List.filterMap_cons]
    simp [NativeOrdinaryDistributedTickets.read,j,seen,later]
  have size := congrArg List.length eq
  simp only [List.length_append,List.length_cons,List.length_range] at size
  have inRange : seen.length<n := by omega
  have at_ := congrArg (fun xs : List Nat => xs[seen.length]?) eq
  change (seen++j::later)[seen.length]?=(List.range n)[seen.length]? at at_
  rw [List.getElem?_append_right le_rfl,Nat.sub_self] at at_
  have end_ : seen.length<(List.range n).length := by simpa using inRange
  have same : j=seen.length := Option.some.inj (at_.trans (by simp [List.getElem?_eq_getElem end_]))
  change seen.length=j ∧ j<n
  exact ⟨same.symm,(by rw [same];exact inRange)⟩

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
      obtain ⟨index,within⟩ := ordinal P seen rest a key whole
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

local notation "OutCall" => fun k : I => NativeOrdinaryWorldCalls.Call
  (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
  (NativeOrdinaryDistributedSweep.Memo P (entry P k) (registered P k)) (entry P k).2.tail.length

def Completed (k : I) (j : Nat) (c : OutCall k) : Prop :=
  let done_ := ((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call
    j c.memo.2 c.before.1.mail).1.resident
  (done_.cache=none → ∀ h,∃o∈done_.state.samples,o.handle=h) ∧
    (j=NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k))-1 → done_.cache=none)

theorem retired (taken rest : List (A×Nat)) (a : A) (k : I) (whole : taken++(a,k.val)::rest=queue) :
    ∀c : OutCall k,c∈NativeOrdinaryPublishedLabels.calls P (entry P k) (registered P k) (a.val-(offsets P).get k)
      ((NativeOrdinaryPublishedLabels.prefix_ P taken).caches.read k) (NativeOrdinaryPublishedLabels.prefix_ P taken).shared →
      Completed P k (a.val-(offsets P).get k) c := by
  let packet := entry P k
  let j := a.val-(offsets P).get k
  let st := NativeOrdinaryPublishedLabels.prefix_ P taken
  let outDriver := NativeOrdinaryOutputSweep.driver P packet (registered P k) j
  have valid := actual P taken ((a,k.val)::rest) whole k
  obtain ⟨idx,active⟩ := ordinal P taken rest a k whole
  rw [idx,←NativeOrdinaryRetirementOrder.prefix P taken] at valid
  intro c present
  have old := NativeOrdinarySelectedContinuations.calls outDriver (Eligible P packet (registered P k) j)
    (fun r bits world p hit => pivot P packet (registered P k) j r bits world.1 p hit)
    (st.caches.read k).items ⟨st.shared,(st.caches.read k).opened,[],0,0,0,0⟩ valid c present
  let f := NativeOrdinaryExteriorHistory.frame P packet (registered P k) j
  let mail := NativeOrdinaryMailbox.receive P packet c.memo.1 c.before.1.mail.bank c.before.1.mail.law f.slice.lower
  have result := NativeOrdinaryResumeExhaustion.call P packet (registered P k) c.memo.1 j active
    c.memo.2.resident mail c.memo.2.valid old
  exact ⟨result.1,result.2.1⟩

end UndirectedSSSP.NativeOrdinaryRetiringCalls
