import NativeOrdinaryAtomRetirements
import NativeOrdinaryFundedOpenings

/-! The actual opening of an atom leaves exactly two possibilities at a ticket. It was already returned by an earlier callback, or a callback of this very ticket services it. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryActivationCase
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

def ClosedAt (past : List (A×Nat)) (a : A) := ∃c : Call_,
  c∈calls P r known (a.val-(offsets P).get k) ((prefix_ P past).caches.read k) (prefix_ P past).shared ∧ c.memo.1=i ∧
  (((NativeOrdinaryCallbackRuntime.install P r known c.memo.1).call (a.val-(offsets P).get k) c.memo.2 c.before.1.mail).1.resident.cache)=none

def Earlier (taken : List (A×Nat)) := ∃past a later,taken=past++(a,k.val)::later ∧ ClosedAt P k i past a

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

private theorem same (past : List (A×Nat)) (a : A) (denied : ¬ClosedAt P k i past a) :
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
        exact False.elim (denied ⟨c,mem,which,no⟩)
      · simp [which]
  have yes := NativeOrdinaryAtomRetirements.ledger P k i j (st.caches.read k) st.shared
  have agree : xs.map (kept (d j) rate)=xs.map (fun c => rate c.memo) := List.map_congr_left.mpr equal
  change bill rate xs+unused unit_ out.opened=balance (st.caches.read k) ∧ pending rate out.items=(xs.map _).sum at yes
  rw [agree] at yes
  change unused unit_ out.opened+pending rate out.items=_
  unfold bill at yes
  omega

theorem conserved (past : List (A×Nat)) (none_ : ¬Earlier P k i past) :
    balance ((prefix_ P past).caches.read k)=1 := by
  induction past using List.reverseRecOn with
  | nil =>
    let initial := NativeOrdinaryOutputAgenda.initial P tasks
    have init : initial.caches.read k=((tasks).read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
    have built : (tasks).read k=prog := NativeOrdinaryWorldBanks.prepared _ k
    change balance (initial.caches.read k)=1
    rw [init,built]
    change unused unit_ (Vector.replicate _ false)+0=1
    classical
    simp [unused]
  | append_singleton past p ih =>
    obtain ⟨a,t⟩ := p
    have old := ih (by
      rintro ⟨xs,b,ys,eq,closed⟩
      exact none_ ⟨xs,b,ys++[(a,t)],by rw [eq];simp [List.append_assoc],closed⟩)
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
        exact (same P slot i past a (fun closed => none_ ⟨past,a,[],rfl,closed⟩)).trans old
      · dsimp only
        rw [NativeOrdinaryWorldBanks.other _ slot k _ eq]
        exact old
    next => exact old

theorem called (past : List (A×Nat)) (a : A)
    (opened : (((prog).tick (a.val-(offsets P).get k) ((prefix_ P past).caches.read k) (prefix_ P past).shared).1.opened.get i)=true) :
    Earlier P k i past ∨ ∃c : Call_,c∈calls P r known (a.val-(offsets P).get k) ((prefix_ P past).caches.read k)
      (prefix_ P past).shared ∧ c.memo.1=i := by
  classical
  by_cases early : Earlier P k i past
  · exact .inl early
  · right
    let st := prefix_ P past
    let j := a.val-(offsets P).get k
    let log := calls P r known j (st.caches.read k) st.shared
    let out := ((prog).tick j (st.caches.read k) st.shared).1
    have zero : unused unit_ out.opened=0 := by
      unfold unused
      apply Finset.sum_eq_zero
      intro x _
      by_cases eq : x=i
      · subst x
        simp [show out.opened.get i=true from opened]
      · simp [eq]
    have paid := (NativeOrdinaryAtomRetirements.ledger P k i j (st.caches.read k) st.shared).1
    change bill rate log+unused unit_ out.opened=balance (st.caches.read k) at paid
    rw [conserved P k i past early,zero,Nat.add_zero] at paid
    by_contra! empty
    have none_ : log.map (fun c => rate c.memo)=log.map (fun _ => 0) :=
      List.map_congr_left.mpr (fun c mem => by simp [empty c mem])
    change (log.map (fun c => rate c.memo)).sum=1 at paid
    rw [none_] at paid
    simp at paid

end UndirectedSSSP.NativeOrdinaryActivationCase
