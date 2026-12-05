import NativeOrdinaryFinalMasks
import NativeOrdinaryRetiringCalls
import NativeOrdinaryWorldCallBudget

/-! Every ordinary atom has a retiring call in the actual output queue.
Until that call its single initial unit is either attached to the unspent
opening bit or to its surviving memo. The last ticket spends every bit. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryAtomRetirements
open scoped BigOperators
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
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h)
local notation "W" => Shared P × Book P
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "tasks" => NativeOrdinaryOutputAgenda.plans P
local notation "step_" => NativeOrdinaryOutputAgenda.visit P tasks (offsets P)
local notation "agenda" => NativeOrdinaryTicketDispatch.stream P
abbrev ChildIndex (k : I) := Fin ((entry P k).2.tail.length+1)
abbrev ChildMemo (k : I) := Memo P (entry P k) (registered P k)
abbrev OutCall (k : I) := Call W (ChildMemo P k) (entry P k).2.tail.length
private abbrev unit (k : I) (i x : ChildIndex P k) : Nat := if x=i then 1 else 0

private abbrev rate (k : I) (i : ChildIndex P k) (mem : ChildMemo P k) := unit P k i mem.1
private abbrev balance (k : I) (i : ChildIndex P k) :=
  NativeOrdinaryDistributedCallBounds.credit P (entry P k) (registered P k) (unit P k i)
local notation "taskAt" => fun k : I => NativeOrdinaryOutputSweep.compile P (entry P k) (registered P k)
local notation "driverAt" => fun k : I => NativeOrdinaryOutputSweep.driver P (entry P k) (registered P k)

def Returned (k : Fin (rows P).length) (i : ChildIndex P k) : Prop := ∃past a rest,past++(a,k.val)::rest=agenda ∧
  let st := prefix_ P past
  let j := a.val-(offsets P).get k
  ∃c∈calls P (entry P k) (registered P k) j (st.caches.read k) st.shared,c.memo.1=i ∧
    (((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache)=none

theorem ledger (k : Fin (rows P).length) (i : ChildIndex P k) (j : Nat) (cache : Cache P (entry P k) (registered P k)) (w : W) :
    let log := calls P (entry P k) (registered P k) j cache w
    let out := ((taskAt k).tick j cache w).1
    bill (rate P k i) log + unused (unit P k i) out.opened=(balance P k i) cache ∧ pending (rate P k i) out.items=(log.map (kept ((driverAt k) j) (rate P k i))).sum := by
  let begin_ : Acc W (ChildMemo P k) (NativeBranchPieceAccess.height P (entry P k).1) (entry P k).2.tail.length := ⟨w,cache.opened,[],0,0,0,0⟩
  let end_ := NativeOrdinaryWorldSweep.sweep ((driverAt k) j) cache.items begin_
  let valid := NativeOrdinaryDistributedProbeLedger.valid P (entry P k) (registered P k) j
  have checks : NativeOrdinaryWorldProbes.Valid ((driverAt k) j) := ⟨fun span bits s p hit => valid.position span bits s.1 p hit,
    fun span bits s => valid.flags span bits s.1⟩
  have run := NativeOrdinaryWorldCallBudget.sweep ((driverAt k) j) (rate P k i) (unit P k i) checks (fun _ => rfl) cache.items begin_
  have saved := NativeOrdinaryWorldCallBudget.sweep_saved ((driverAt k) j) (rate P k i) cache.items begin_
  change bill (rate P k i) (calls P (entry P k) (registered P k) j cache w)+unused (unit P k i) end_.opened=pending (rate P k i) cache.items+unused (unit P k i) cache.opened at run
  change pending (rate P k i) end_.reverse=0+((calls P (entry P k) (registered P k) j cache w).map (kept ((driverAt k) j) (rate P k i))).sum at saved
  change _=unused (unit P k i) cache.opened+pending (rate P k i) cache.items ∧ pending (rate P k i) end_.reverse.reverse=_
  exact ⟨run.trans (Nat.add_comm ..), by simpa only [pending,List.map_reverse,List.sum_reverse,Nat.zero_add] using saved⟩

theorem map_rates {X : Type} (xs : List X) {f g : X→Nat} (law : ∀x∈xs,f x=g x) :
    xs.map f=xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x::xs.map f=g x::xs.map g
    rw [law x List.mem_cons_self,ih (fun z h => law z (List.mem_cons_of_mem _ h))]

theorem kept_rate (r : NativeBranchPieceCalendars.Packet P) (saved : r∈rows P) (j : Nat)
    (price : Fin (r.2.tail.length+1)→Nat) (c : Call W (Memo P r saved) r.2.tail.length) :
    kept (NativeOrdinaryOutputSweep.driver P r saved j) (fun m => price m.1) c=
      if (((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache).isSome
      then price c.memo.1 else 0 := by
  let direct := NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved)
  let child := (direct c.memo.1).call j c.memo.2 c.before.1.mail
  change ((if child.1.resident.cache.isSome then some (⟨c.memo.1,child.1⟩ : Memo P r saved) else none).map
    (fun m => price m.1)).getD 0=_
  calc
    _ = (if child.1.resident.cache.isSome then price c.memo.1 else 0) := by split <;> rfl
    _ = _ := by
      apply congrArg (fun b : Bool => if b then price c.memo.1 else 0)
      dsimp only [child,direct]
      rw [NativeOrdinaryOnlineService.direct_at]

private theorem same (k : Fin (rows P).length) (i : ChildIndex P k) (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=agenda)
    (denied : ¬Returned P k i) :
    let st := prefix_ P past
    let j := a.val-(offsets P).get k
    let out := ((taskAt k).tick j (st.caches.read k) st.shared).1
    (balance P k i) out=(balance P k i) (st.caches.read k) := by
  let st := prefix_ P past
  let j := a.val-(offsets P).get k
  let xs := calls P (entry P k) (registered P k) j (st.caches.read k) st.shared
  let out := ((taskAt k).tick j (st.caches.read k) st.shared).1
  have equal (c : (OutCall P k)) (mem : c∈xs) : kept ((driverAt k) j) (rate P k i) c=(rate P k i) c.memo := by
    change kept ((driverAt k) j) (fun m => (unit P k i) m.1) c=(rate P k i) c.memo
    rw [kept_rate]
    split
    · rfl
    next missing =>
      by_cases which : c.memo.1=i
      · have no : (((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache)=none :=
          by cases saved : (((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache) <;> simp_all
        exact False.elim (denied ⟨past,a,rest,whole,c,mem,which,no⟩)
      · simp [rate,unit,which]
  have yes := ledger P k i j (st.caches.read k) st.shared
  have agree : xs.map (kept ((driverAt k) j) (rate P k i))=xs.map (fun c => (rate P k i) c.memo) := map_rates xs equal
  change bill (rate P k i) xs+unused (unit P k i) out.opened=(balance P k i) (st.caches.read k) ∧ pending (rate P k i) out.items=(xs.map _).sum at yes
  rw [agree] at yes
  change unused (unit P k i) out.opened+pending (rate P k i) out.items=_
  exact (congrArg (fun v => unused (unit P k i) out.opened+v) yes.2).trans ((Nat.add_comm ..).trans yes.1)

private theorem conserved (k : Fin (rows P).length) (i : ChildIndex P k) (past rest : List (A×Nat)) (whole : past++rest=agenda) (none_ : ¬Returned P k i) :
    (balance P k i) ((prefix_ P past).caches.read k)=1 := by
  induction past using List.reverseRecOn generalizing rest with
  | nil =>
    let initial := NativeOrdinaryOutputAgenda.initial P tasks
    have init : initial.caches.read k=((tasks).read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
    have built : (tasks).read k=(taskAt k) := NativeOrdinaryWorldBanks.prepared _ k
    change (balance P k i) (initial.caches.read k)=1
    rw [init,built]
    change unused (unit P k i) (Vector.replicate _ false)+0=1
    classical
    simp [unused,unit]
  | append_singleton past p ih =>
    obtain ⟨a,t⟩ := p
    have before : past++(a,t)::rest=agenda := by simpa only [List.append_assoc,List.singleton_append] using whole
    have old := ih ((a,t)::rest) before
    have fork : prefix_ P (past++[(a,t)])=step_ a t (prefix_ P past) := by simp [prefix_,List.foldl_append]
    rw [fork]
    unfold NativeOrdinaryOutputAgenda.visit
    split
    next bound =>
      let slot : I := ⟨t,bound⟩
      by_cases eq : slot=k
      · obtain rfl := eq
        dsimp only
        rw [NativeOrdinaryWorldBanks.written,show (tasks).read slot=NativeOrdinaryOutputSweep.compile P (entry P slot) (registered P slot)
          from NativeOrdinaryWorldBanks.prepared _ slot]
        exact (same P slot i past rest a before none_).trans old
      · dsimp only
        rw [NativeOrdinaryWorldBanks.other _ slot k _ eq]
        exact old
    next => exact old

private theorem posted (k : Fin (NativeBranchPieceCalendars.rows P).length) : ∃past a rest,past++(a,k.val)::rest=agenda ∧ a.val-(offsets P).get k=(NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k)))-1 := by
  have fits : (NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k)))-1<(NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k))) := by unfold NativeBranchPayments.count;omega
  have inStream : (NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P (entry P k)))-1∈(agenda).filterMap (NativeOrdinaryDistributedTickets.read P k) := by
    rw [NativeOrdinaryDistributedTickets.history]
    exact List.mem_range.mpr fits
  obtain ⟨⟨a,t⟩,at_,id⟩ := List.mem_filterMap.mp inStream
  by_cases same : t=k.val
  · subst t
    obtain ⟨past,rest,happened⟩ := List.append_of_mem at_
    exact ⟨past,a,rest,happened.symm,by simpa [NativeOrdinaryDistributedTickets.read] using id⟩
  · simp [NativeOrdinaryDistributedTickets.read,same] at id

theorem returned (k : Fin (rows P).length) (i : ChildIndex P k) : Returned P k i := by
  by_contra none_
  obtain ⟨past,a,rest,whole,last⟩ := posted P k
  let st := prefix_ P past
  let j := a.val-(offsets P).get k
  let log := calls P (entry P k) (registered P k) j (st.caches.read k) st.shared
  let out := ((taskAt k).tick j (st.caches.read k) st.shared).1
  have old := conserved P k i past ((a,k.val)::rest) whole none_
  have opened : ∀v,out.opened.get v=true := by
    have final := NativeOrdinaryFinalMasks.opened P k past a last
    rw [←NativeOrdinaryRetirementOrder.prefix P past] at final
    have same := congrArg Prod.fst (NativeOrdinaryOutputSweep.tick P (entry P k) (registered P k) j (st.caches.read k) st.shared)
    intro v
    change (((taskAt k).tick j (st.caches.read k) st.shared).1.opened.get v)=true
    rw [same]
    exact final v
  have paid := (ledger P k i j (st.caches.read k) st.shared).1
  change bill (rate P k i) log+unused (unit P k i) out.opened=(balance P k i) (st.caches.read k) at paid
  rw [old,show unused (unit P k i) out.opened=0 by simp [unused,opened],Nat.add_zero] at paid
  have target : ∃c∈log,c.memo.1=i := by
    by_contra! empty
    have clear : log.map (fun c => (rate P k i) c.memo)=log.map (fun _ => 0) :=
      map_rates log (fun c mem => by simp [rate,unit,empty c mem])
    change (log.map (fun c => (rate P k i) c.memo)).sum=1 at paid
    rw [clear] at paid
    simp at paid
  obtain ⟨c,seen,which⟩ := target
  have end_ := (NativeOrdinaryRetiringCalls.retired P past rest a k whole c seen).2 last
  exact none_ ⟨past,a,rest,whole,c,seen,which,end_⟩

end UndirectedSSSP.NativeOrdinaryAtomRetirements
