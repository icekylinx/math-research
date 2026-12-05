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

def Returned : Prop := ∃past a rest,past++(a,k.val)::rest=agenda ∧
  let st := prefix_ P past
  let j := a.val-(offsets P).get k
  ∃c∈calls P r known j (st.caches.read k) st.shared,c.memo.1=i ∧
    (((NativeOrdinaryCallbackRuntime.install P r known c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache)=none

private theorem ledger (j : Nat) (cache : Cache P r known) (w : W) :
    let log := calls P r known j cache w
    let out := ((prog).tick j cache w).1
    bill rate log + unused unit_ out.opened=balance cache ∧ pending rate out.items=(log.map (kept (d j) rate)).sum := by
  let begin_ : Acc W M (NativeBranchPieceAccess.height P r.1) r.2.tail.length := ⟨w,cache.opened,[],0,0,0,0⟩
  let end_ := NativeOrdinaryWorldSweep.sweep (d j) cache.items begin_
  let valid := NativeOrdinaryDistributedProbeLedger.valid P r known j
  have checks : NativeOrdinaryWorldProbes.Valid (d j) := ⟨fun span bits s p hit => valid.position span bits s.1 p hit,
    fun span bits s => valid.flags span bits s.1⟩
  have run := NativeOrdinaryWorldCallBudget.sweep (d j) rate unit_ checks (fun _ => rfl) cache.items begin_
  have saved := NativeOrdinaryWorldCallBudget.sweep_saved (d j) rate cache.items begin_
  change bill rate (calls P r known j cache w)+unused unit_ end_.opened=pending rate cache.items+unused unit_ cache.opened at run
  change pending rate end_.reverse=0+((calls P r known j cache w).map (kept (d j) rate)).sum at saved
  change _=unused unit_ cache.opened+pending rate cache.items ∧ pending rate end_.reverse.reverse=_
  exact ⟨run.trans (Nat.add_comm ..), by simpa only [pending,List.map_reverse,List.sum_reverse,Nat.zero_add] using saved⟩

private theorem kept_ (j : Nat) (c : Call_) :
    kept (d j) rate c=
      if (((NativeOrdinaryCallbackRuntime.install P r known c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache).isSome
      then rate c.memo else 0 := by
  let direct := NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r known)
  let child := (direct c.memo.1).call j c.memo.2 c.before.1.mail
  change ((if child.1.resident.cache.isSome then some (⟨c.memo.1,child.1⟩ : M) else none).map rate).getD 0=_
  dsimp only [child,direct]
  rw [NativeOrdinaryOnlineService.direct_at]
  split <;> rfl

private theorem same (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=agenda)
    (denied : ¬Returned P k i) :
    let st := prefix_ P past
    let j := a.val-(offsets P).get k
    let out := ((prog).tick j (st.caches.read k) st.shared).1
    balance out=balance (st.caches.read k) := by
  let st := prefix_ P past
  let j := a.val-(offsets P).get k
  let xs := calls P r known j (st.caches.read k) st.shared
  let out := ((prog).tick j (st.caches.read k) st.shared).1
  have equal (c : Call_) (mem : c∈xs) : kept (d j) rate c=rate c.memo := by
    rw [kept_]
    split
    · rfl
    next missing =>
      by_cases which : c.memo.1=i
      · have no : (((NativeOrdinaryCallbackRuntime.install P r known c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache)=none :=
          by cases saved : (((NativeOrdinaryCallbackRuntime.install P r known c.memo.1).call j c.memo.2 c.before.1.mail).1.resident.cache) <;> simp_all
        exact False.elim (denied ⟨past,a,rest,whole,c,mem,which,no⟩)
      · simp [which]
  have yes := ledger P k i j (st.caches.read k) st.shared
  have agree : xs.map (kept (d j) rate)=xs.map (fun c => rate c.memo) := List.map_congr_left.mpr equal
  change bill rate xs+unused unit_ out.opened=balance (st.caches.read k) ∧ pending rate out.items=(xs.map _).sum at yes
  rw [agree] at yes
  change unused unit_ out.opened+pending rate out.items=_
  unfold bill at yes
  omega

private theorem conserved (past rest : List (A×Nat)) (whole : past++rest=agenda) (none_ : ¬Returned P k i) :
    balance ((prefix_ P past).caches.read k)=1 := by
  induction past using List.reverseRecOn generalizing rest with
  | nil =>
    let initial := NativeOrdinaryOutputAgenda.initial P tasks
    have init : initial.caches.read k=(tasks.read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
    have built : tasks.read k=prog := NativeOrdinaryWorldBanks.prepared _ k
    change balance (initial.caches.read k)=1
    rw [init,built]
    change unused unit_ (Vector.replicate _ false)+0=1
    classical
    simp [unused]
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
        rw [NativeOrdinaryWorldBanks.written,show tasks.read slot=NativeOrdinaryOutputSweep.compile P (entry P slot) (registered P slot)
          from NativeOrdinaryWorldBanks.prepared _ slot]
        exact (same P slot i past rest a before none_).trans old
      · dsimp only
        rw [NativeOrdinaryWorldBanks.other _ slot k _ eq]
        exact old
    next => exact old

private theorem posted : ∃past a rest,past++(a,k.val)::rest=agenda ∧ a.val-(offsets P).get k=ticks-1 := by
  have fits : ticks-1<ticks := by unfold NativeBranchPayments.count;omega
  have inStream : ticks-1∈agenda.filterMap (NativeOrdinaryDistributedTickets.read P k) := by
    rw [NativeOrdinaryDistributedTickets.history]
    exact List.mem_range.mpr fits
  obtain ⟨⟨a,t⟩,at_,id⟩ := List.mem_filterMap.mp inStream
  by_cases same : t=k.val
  · subst t
    obtain ⟨past,rest,happened⟩ := List.eq_append_cons_of_mem at_
    exact ⟨past,a,rest,happened.1.symm,by simpa [NativeOrdinaryDistributedTickets.read] using id⟩
  · simp [NativeOrdinaryDistributedTickets.read,same] at id

theorem returned : Returned P k i := by
  by_contra none_
  obtain ⟨past,a,rest,whole,last⟩ := posted P k
  let st := prefix_ P past
  let j := a.val-(offsets P).get k
  let log := calls P r known j (st.caches.read k) st.shared
  let out := ((prog).tick j (st.caches.read k) st.shared).1
  have old := conserved P k i past ((a,k.val)::rest) whole none_
  have opened : ∀v,out.opened.get v=true := by
    have final := NativeOrdinaryFinalMasks.opened P k past a last
    rw [←NativeOrdinaryRetirementOrder.prefix P past] at final
    have same := congrArg Prod.fst (NativeOrdinaryOutputSweep.tick P r known j (st.caches.read k) st.shared)
    exact same.symm ▸ final
  have paid := (ledger P k i j (st.caches.read k) st.shared).1
  change bill rate log+unused unit_ out.opened=balance (st.caches.read k) at paid
  rw [old,show unused unit_ out.opened=0 by simp [unused,opened],Nat.add_zero] at paid
  have target : ∃c∈log,c.memo.1=i := by
    by_contra! empty
    have clear : log.map (fun c => rate c.memo)=log.map (fun _ => 0) :=
      List.map_congr_left.mpr (fun c mem => by simp [empty c mem])
    change (log.map (fun c => rate c.memo)).sum=1 at paid
    rw [clear] at paid
    simp at paid
  obtain ⟨c,seen,which⟩ := target
  have end_ := (NativeOrdinaryRetiringCalls.retired P past rest a k whole c seen).2 last
  exact none_ ⟨past,a,rest,whole,c,seen,which,end_⟩

end UndirectedSSSP.NativeOrdinaryAtomRetirements
