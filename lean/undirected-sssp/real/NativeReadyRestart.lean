import NativeCoalescedReceipts
import NativeOtherGroups

/-! Reuse the exhausted physical ready heap at the next observation. The
addressed notifications are the pending physical receipts and the tickets
exposed by group sweeps. Only the current physical raw value is offered. -/

noncomputable section
namespace UndirectedSSSP.NativeReadyRestart

open scoped NNReal
open NativeReadyOffers (Gate Good State)
open HandledHeap (Site potential)
open NativeCuts (Cut)
open IndexedPassiveRetirement (Addressing Storage)
open ClosedPhysicalRoot (Ports)
open PhysicalBusiness (Body GraphRows)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

abbrev Raw (n : Nat) := Vector (Option ℝ≥0) n
abbrev Heap (n : Nat) := HandledBodyDijkstra.State n ℝ≥0

def desired (gate : Gate n) (raw : Raw n) (i : Site n) := (raw.get i).filter (gate i)

/-- An exhausted heap begins with every live slot absent. As tickets are
exposed, each live slot is either absent or already carries its exact price. -/
def Partial (gate : Gate n) (raw : Raw n) (s : Heap n) : Prop :=
  ∀ i, s.done.get i=none → s.raw.get i=none ∨ s.raw.get i=desired gate raw i

def enable (gate : Gate n) (raw : Raw n) (s : Heap n) (i : Site n) : Heap n × Nat :=
  match desired gate raw i with
  | none => (s,1)
  | some z => let out := HandledBodyDijkstra.offer s i z; (out.1,out.2+1)

private theorem enabled (gate : Gate n) (raw : Raw n) {s : Heap n} (heap : HandledBodyDijkstra.Good s)
    (known : Partial gate raw s) (i : Site n) :
    let out := enable gate raw s i
    HandledBodyDijkstra.Good out.1 ∧ out.1.done=s.done ∧
      (∀ j, s.done.get j=none → out.1.raw.get j=if j=i then desired gate raw j else s.raw.get j) ∧
      out.2+potential out.1.queue.forest≤potential s.queue.forest+5 := by
  cases price : desired gate raw i with
  | none =>
    simp only [enable,price]
    refine ⟨heap,trivial,?_,by omega⟩
    intro j live
    by_cases eq : j=i
    · subst j
      simpa [price] using (known i live).elim id (fun h => h.trans price)
    · simp [eq]
  | some z =>
    simp only [enable,price]
    have paid := HandledBodyDijkstra.offer_credit heap i z
    refine ⟨HandledBodyDijkstra.offer_good heap i z,HandledBodyDijkstra.offer_done ..,?_,by omega⟩
    intro j live
    have exec := congrFun (HandledBodyDijkstra.offer_bank s i z) j
    change (HandledBodyDijkstra.offer s i z).1.raw.get j=RawRetirement.write s.raw.get i z j at exec
    rw [exec]
    by_cases eq : j=i
    · subst j
      obtain free | old := known i live
      · simp [RawRetirement.write,RawRetirement.improved,free,price]
      · simp [RawRetirement.write,RawRetirement.improved,old,price]
    · simp [RawRetirement.write,eq]

def pull (gate : Gate n) (raw : Raw n) : List (Site n) → Heap n → Heap n × Nat
  | [],s => (s,0)
  | x::xs,s =>
    let head := enable gate raw s x
    let rest := pull gate raw xs head.1
    (rest.1,head.2+rest.2)

private theorem pulled (gate : Gate n) (raw : Raw n) (xs : List (Site n)) {s : Heap n}
    (heap : HandledBodyDijkstra.Good s) (known : Partial gate raw s) :
    let out := pull gate raw xs s
    HandledBodyDijkstra.Good out.1 ∧ out.1.done=s.done ∧
      (∀ j, s.done.get j=none → out.1.raw.get j=if j∈xs then desired gate raw j else s.raw.get j) ∧
      out.2+potential out.1.queue.forest≤potential s.queue.forest+5*xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨heap,rfl,by simp [pull],by simp [pull]⟩
  | cons x xs ih =>
    let head := enable gate raw s x
    let tail := pull gate raw xs head.1
    obtain ⟨ok,done_,slots,cost⟩ := enabled gate raw heap known x
    change head.1.done=s.done at done_
    have partial_ : Partial gate raw head.1 := by
      intro i live
      rw [done_] at live
      rw [show head.1.raw.get i=_ from slots i live]
      by_cases eq : i=x
      · exact .inr (ite_eq_left eq)
      · rw [ite_eq_right eq]; exact known i live
    obtain ⟨valid,bits,field,fee⟩ := ih ok partial_
    refine ⟨valid,bits.trans done_,?_,?_⟩
    · intro j live
      change tail.1.raw.get j=_
      rw [show tail.1.raw.get j=_ from field j (done_ ▸ live),show head.1.raw.get j=_ from slots j live]
      by_cases a : j=x <;> by_cases b : j∈xs <;> simp [a,b]
    · change head.2+potential head.1.queue.forest≤potential s.queue.forest+5 at cost
      change tail.2+potential tail.1.queue.forest≤potential head.1.queue.forest+5*xs.length at fee
      change head.2+tail.2+potential tail.1.queue.forest≤potential s.queue.forest+5*(xs.length+1)
      omega

def restart (gate : Gate n) (raw : Raw n) (xs : List (Site n)) (s : State n) : State n × Nat :=
  let result := pull gate raw xs s.ready
  (⟨raw,result.1⟩,result.2)

/-- The addressed list may contain duplicates or retired tickets. A full
address scan is unnecessary whenever all newly eligible live tickets have
been reported. The same physical heap is reused and its potential telescopes. -/
theorem restarted (previous next : Gate n) (raw : Raw n) (xs : List (Site n)) {s : State n}
    (good : Good previous s) (quiet : ∀ i, NativeReadyDrain.eligible previous s i=none)
    (covered : ∀ i z, s.ready.done.get i=none → raw.get i=some z → next i z=true → i∈xs) :
    let out := restart next raw xs s
    Good next out.1 ∧ out.1.raw=raw ∧ out.1.ready.done=s.ready.done ∧
      out.2+NativeReadyClosure.credit out.1≤NativeReadyClosure.credit s+35*xs.length := by
  have empty (i : Site n) (live : s.ready.done.get i=none) : s.ready.raw.get i=none := by
    have same := (NativeReadyOffers.pending previous good i).trans (quiet i)
    simpa [HandledBodyDijkstra.State.pending,live] using same
  obtain ⟨valid,bits,fields,cost⟩ := pulled next raw xs good.heap (fun i live => .inl (empty i live))
  refine ⟨⟨valid,?_⟩,rfl,bits,?_⟩
  · intro i live
    change (pull next raw xs s.ready).1.done.get i=none at live
    rw [bits] at live
    change (pull next raw xs s.ready).1.raw.get i=desired next raw i
    rw [fields i live]
    by_cases hit : i∈xs
    · simp [hit]
    · rw [ite_eq_right hit,empty i live]
      cases price : raw.get i with
      | none => simp [desired,price]
      | some z =>
        have absent : next i z≠true := fun h => hit (covered i z live price h)
        simp [desired,price,Option.filter,absent]
  · simpa only [restart,NativeReadyClosure.credit,Nat.mul_assoc,show 7*5=35 by decide,←Nat.mul_assoc] using HeapDeleteCost.scale_credit cost

variable {A T V Id : Type*} {n a r : Nat} {graph : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
variable [DecidableEq T] {ports : Ports A T} {rows : GraphRows graph point}

/-- An indexed exterior delivery followed by an observation on the same gate.
The actual receipt addresses themselves cover every candidate; no supplied
visibility or change-of-price certificate appears in this case. Padded slots
are excluded by the concrete frame-based gate. -/
theorem received (compare : DecidableLE ℝ) (idx : NativeCutPatches.Index tree)
    (loc : NativePhysicalCalendar.Addressing A T tree) (addr : Addressing T n)
    (dispatch : IndexedNativeCalendar.Dispatch ports rows a r) (handle : A) (key : ℝ) (serial : Nat)
    (snapshot : Body T) (front : ProxyCalendar.Fire → Cut ℝ) (store : Storage n ℝ≥0)
    (valid : store.view addr=snapshot.bank) {prior : Array NativeCutTable.Face} {snap : NativeFrameRun.Snapshot}
    {v : NativeCutPatches.Visit tree} (actual : NativeFrameRun.Located 0 prior snap v)
    (buffer : NativeCoalescedReceipts.Buffer n) (clean : NativeCoalescedReceipts.Good buffer)
    (s : State n) (rawBefore : ∀ x, s.bank.raw (addr.slot x)=snapshot.bank.raw x)
    (good : Good (NativeReadyFrames.current compare idx loc addr snap) s)
    (quiet : ∀ i, NativeReadyDrain.eligible (NativeReadyFrames.current compare idx loc addr snap) s i=none) :
    let gate := NativeReadyFrames.current compare idx loc addr snap
    let sent := NativeCoalescedReceipts.receive addr dispatch handle key serial snapshot front store buffer
    let out := restart gate sent.1.storage.raw sent.2.touched s
    Good gate out.1 ∧ out.1.raw=sent.1.storage.raw ∧ out.1.ready.done=s.ready.done ∧
      out.2+NativeReadyClosure.credit out.1≤NativeReadyClosure.credit s+35*sent.2.touched.length := by
  let gate := NativeReadyFrames.current compare idx loc addr snap
  let fire := ClosedPhysicalRoot.event ports handle key serial
  let body := (rows.deliver fire front snapshot).1
  let sent := NativeCoalescedReceipts.receive addr dispatch handle key serial snapshot front store buffer
  obtain ⟨_,stored,changed,_,_⟩ := NativeCoalescedReceipts.received addr dispatch handle key serial snapshot front store valid buffer clean
  apply restarted gate gate sent.1.storage.raw sent.2.touched good quiet
  intro i z live price seen
  let x := addr.decode i
  have real : addr.slot x=i := ((NativeReadyFrames.gate_exact compare idx loc addr actual i z).mp seen).1
  have storedAt : sent.1.storage.raw.get (addr.slot x)=body.bank.raw x :=
    congrArg (fun b : RawRetirement.Bank T ℝ≥0 => b.raw x) stored
  rw [←real]
  apply changed
  intro same
  have old : s.bank.raw i=some z := by
    rw [←real,rawBefore,←show body.bank.raw x=snapshot.bank.raw x from same,←storedAt,real,price]
  have admits : NativeReadyDrain.eligible gate s i=some z := RawRetirement.eligible_some.mpr ⟨live,old,seen⟩
  exact Option.some_ne_none z (admits.symm.trans (quiet i))

end UndirectedSSSP.NativeReadyRestart
