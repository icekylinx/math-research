import NativeOrdinaryWorldContinuations
import NativeOrdinaryDistributedTickets
import NativeOrdinaryPacketAccount

/-! Every surviving physical child checkpoint is a continuation of actual
mailbox receives on a subsequence of its own packet clock. The statement
holds at every agenda prefix, including between visits to different
components or pieces. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedHistory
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

def History (times : List Nat) (mem : Memo P r saved) : Prop :=
  ∃lo,∃events : List (Nat×List (Incoming P r mem.1)),(events.map Prod.fst).Sublist times ∧
    mem.2.resident=exec mem.1 lo events

variable (times : List Nat)
theorem licensed (j : Nat) : License (d j) (History P r saved times) (History P r saved (times++[j])) := by
  constructor
  · intro pivot
    refine ⟨pivot.key,[],List.nil_sublist _,?_⟩
    change ((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) pivot.index).openAt pivot.key).resident=_
    rw [NativeOrdinaryOnlineService.direct_at]
    rfl
  · intro i mem world kept previous held
    obtain ⟨lo,events,chron,prefix_⟩ := previous
    let task := NativeOrdinaryCallbackRuntime.install P r saved mem.1
    let out := task.call j mem.2 world.mail
    let raw := (NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) mem.1).call j mem.2 world.mail
    have actual : raw=out := by dsimp only [raw,out,task];rw [NativeOrdinaryOnlineService.direct_at]
    change (if raw.1.resident.cache.isSome then some (⟨mem.1,raw.1⟩ : Memo P r saved) else none)=some kept at held
    rw [actual] at held
    split at held
    · obtain rfl := Option.some.inj held
      let frame := NativeOrdinaryExteriorHistory.frame P r saved j
      let received := NativeOrdinaryMailbox.receive P r mem.1 world.mail.bank world.mail.law frame.slice.lower
      refine ⟨lo,events++[(j,received)],?_,?_⟩
      · rw [List.map_append];exact List.Sublist.append chron (List.Sublist.refl [j])
      · rw [NativeOrdinaryOnlineService.snoc,←prefix_]
        rfl
    · contradiction

theorem tick (j : Nat) (before : Cache P r saved) (world : Shared P)
    (old : Backed (History P r saved times) before.items) :
    Backed (History P r saved (times++[j])) (((op).tick j before world).1.items) := by
  let start : NativeOrdinaryWorldSweep.Acc (Shared P) (Memo P r saved) H r.2.tail.length := ⟨world,before.opened,[],0,0,0,0⟩
  exact NativeOrdinaryWorldContinuations.reverse (NativeOrdinaryWorldContinuations.swept (d j) _ _ (licensed P r saved times j)
    before.items start old (fun _ _ found => by cases found))

local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "init" => NativeOrdinaryDistributedAgenda.initial P (plans P)
local notation "runOne" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)

def Current (seen : List (A×Nat)) (st : Runtime P) : Prop :=
  ∀k : I,Backed (History P (entry P k) (registered P k) (seen.filterMap (NativeOrdinaryDistributedTickets.read P k))) (st.caches.read k).items

theorem initial : Current P [] init := by
  intro k i mem found
  have cache : (init).caches.read k=((plans P).read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
  have built : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) :=
    NativeOrdinaryWorldBanks.prepared _ k
  rw [cache,built,NativeOrdinaryDistributedSweep.initial] at found
  simp only [NativeBranchPieceScan.fresh,List.mem_singleton] at found
  cases found

theorem next (seen : List (A×Nat)) (a : A) (t : Nat) (st : Runtime P) (ok : Current P seen st) :
    Current P (seen++[(a,t)]) (runOne a t st) := by
  intro k
  rw [List.filterMap_append]
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  · rename_i yes
    let key : I := ⟨t,yes⟩
    by_cases same : key=k
    · obtain rfl := same
      have cached := NativeOrdinaryWorldBanks.written st.caches key
        (((plans P).read key).tick (a.val-(offsets P).get key) (st.caches.read key) st.shared).1
      have program : (plans P).read key=NativeOrdinaryDistributedSweep.compile P (entry P key) (registered P key) :=
        NativeOrdinaryWorldBanks.prepared _ key
      dsimp only
      rw [cached,program]
      have span : [(a,t)].filterMap (NativeOrdinaryDistributedTickets.read P key)=[a.val-(offsets P).get key] := by simp [NativeOrdinaryDistributedTickets.read,key]
      rw [span]
      exact tick P (entry P key) (registered P key) _ _ _ _ (ok key)
    · have diff : t≠k.val := fun val => same (Fin.ext val)
      dsimp only
      rw [NativeOrdinaryWorldBanks.other _ key k _ same]
      simpa only [List.filterMap_cons,NativeOrdinaryDistributedTickets.read,ite_eq_right diff,List.filterMap_nil,List.append_nil] using ok k
  · rename_i invalid
    have diff : t≠k.val := fun val => invalid (val.symm ▸ k.isLt)
    simpa [NativeOrdinaryDistributedTickets.read,diff] using ok k

def execute (taken : List (A×Nat)) := taken.foldl (fun st z => runOne z.1 z.2 st) init

theorem actual (taken : List (A×Nat)) : Current P taken (execute P taken) := by
  have fold (xs seen : List (A×Nat)) (st : Runtime P) (ok : Current P seen st) :
      Current P (seen++xs) (xs.foldl (fun u z => runOne z.1 z.2 u) st) := by
    induction xs generalizing seen st with
    | nil => simpa using ok
    | cons z xs ih =>
      simpa only [List.append_assoc,List.singleton_append,List.foldl_cons] using
        (ih (seen++[z]) (runOne z.1 z.2 st) (next P seen z.1 z.2 st ok))
  simpa only [execute,List.nil_append] using fold taken [] init (initial P)

theorem history (taken rest : List (A×Nat)) (prefix_ : taken++rest=NativeOrdinaryTicketDispatch.stream P) (k : I)
    (i : Fin ((entry P k).2.tail.length+1)) (mem : Memo P (entry P k) (registered P k))
    (resident : NativeColdOrder.Item.hot i mem∈((execute P taken).caches.read k).items) :
    History P (entry P k) (registered P k)
      (List.range (NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k)))) mem := by
  obtain ⟨lo,es,sub,saved⟩ := actual P taken k i mem resident
  refine ⟨lo,es,sub.trans ?_,saved⟩
  rw [←NativeOrdinaryDistributedTickets.history P k,←prefix_,List.filterMap_append]
  exact List.sublist_append_left _ _

end UndirectedSSSP.NativeOrdinaryDistributedHistory
