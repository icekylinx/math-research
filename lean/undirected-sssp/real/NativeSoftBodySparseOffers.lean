import NativeSoftBodyWarmCoverage

/-! Dispatch only this body's numbered pending prices. Warm insertion
and the cold scalar queue use the current handled state. A missing
owner or unavailable warm proxy returns its physical address explicitly.
The active matched branch uses the suspended owner table. -/
noncomputable section
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeSoftBodySparseOffers
open scoped NNReal
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedLedger (Sound Receipt Bill)
open NativeSoftBodyWarmCoverage (Covered)
open NativeSoftBodyFirstProxy (Suspended)
open NativeSoftBodyLiveTransfer (Offer)
open NativeSoftBodyFusedOccurrence (At)
open NativeWarmPaths (Spine)
open IndexedPassiveRetirement (Addressing Storage)
open HandledHeap (Queue)
open HeapDeleteCost (workPotential)

def lower (queue : Queue m ℝ) (i : Fin m) (v : ℝ) :=
  NativeWarmMaster.assign m queue i (some ((queue.key.get i).elim v (min v)))

theorem lowered (queue : Queue m ℝ) (good : NativeWarmMaster.Valid queue) (i : Fin m) (v : ℝ) :
    let edit := lower queue i v
    NativeWarmMaster.Valid edit.queue ∧ edit.work+workPotential edit.queue.forest≤workPotential queue.forest+30 ∧
      ∀j,edit.queue.key.get j=if j=i then some ((queue.key.get i).elim v (min v)) else queue.key.get j := by
  have cost := NativeWarmMaster.assign_spec good m (by simpa using Finset.card_le_univ (HandledHeap.liveSet queue.forest)) i
    (some ((queue.key.get i).elim v (min v)))
  have cheap : (lower queue i v).rebuild=false := by
    cases key : queue.key.get i with
    | none => simp [lower,NativeWarmMaster.assign,key]
    | some w => simp [lower,NativeWarmMaster.assign,key,min_le_right]
  have paid := cost.2.2
  change (lower queue i v).work+workPotential (lower queue i v).queue.forest≤
    workPotential queue.forest+30+(if (lower queue i v).rebuild then 257*(m.log2+1) else 0) at paid
  rw [cheap] at paid
  exact ⟨cost.1,by simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using paid,cost.2.1⟩

structure Routed (n m : Nat) where
  cold : Queue m ℝ
  forward : Option (Fin n)
  checks : Nat
  heapWork : Nat

def route (dir : Directory n m) (cur : WarmCursor.Cursor) (s : State n m) (q : Queue m ℝ) (x : Fin n) : Routed n m :=
  match s.world.donors.position.get x with
  | none => ⟨q,some x,1,0⟩
  | some i =>
    if (dir.rows.get i).depth≤cur.previous then
      if (s.master.slots.get i).isSome then ⟨q,none,3,0⟩ else ⟨q,some x,3,0⟩
    else
      match NativeWarmInstall.minimum (s.world.donors.bins.get i) with
      | none => ⟨q,some x,3,0⟩
      | some v =>
        let edit := lower q i v
        ⟨edit.queue,none,3,edit.work⟩

theorem routed (dir : Directory n m) (cur : WarmCursor.Cursor) (s : State n m) (q : Queue m ℝ)
    (good : NativeWarmMaster.Valid q) (x : Fin n) :
    let next := route dir cur s q x
    NativeWarmMaster.Valid next.cold ∧ next.checks≤3 ∧
      next.heapWork+workPotential next.cold.forest≤workPotential q.forest+30 := by
  unfold route
  split
  · exact ⟨good,(by decide : 1≤3),by simp⟩
  · split
    · split <;> exact ⟨good,le_rfl,by simp⟩
    · split
      · exact ⟨good,le_rfl,by simp⟩
      · exact ⟨(lowered q good _ _).1,le_rfl,(lowered q good _ _).2.1⟩

structure Batch (n m : Nat) where
  warm : State n m
  cold : Queue m ℝ
  bill : Bill
  forward : List (Fin n)
  dispatchChecks : Nat
  coldWork : Nat

variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n m) (cur : WarmCursor.Cursor)

def accept : List (Offer n) → State n m → Queue m ℝ → Batch n m
  | [],s,q => ⟨s,q,{},[],0,0⟩
  | v::vs,s,q =>
    let one := NativeSoftBodyFirstProxy.resting owners headers dir cur s v.ticket v.price
    let next := route dir cur one.state q v.ticket
    let rest := accept vs one.state next.cold
    ⟨rest.warm,rest.cold,one.bill.add rest.bill,next.forward.toList++rest.forward,
      one.checks+next.checks+rest.dispatchChecks,next.heapWork+rest.coldWork⟩

theorem measured (xs : List (Offer n)) (s : State n m) (q : Queue m ℝ)
    (ok : Sound dir.rows s) (covered : Covered owners headers dir cur none s) (cold : NativeWarmMaster.Valid q) :
    let out := accept owners headers dir cur xs s q
    Sound dir.rows out.warm ∧ Covered owners headers dir cur none out.warm ∧ NativeWarmMaster.Valid out.cold ∧
    Receipt s out.warm out.bill ∧ out.forward.length≤xs.length ∧ out.dispatchChecks≤7*xs.length ∧
      out.coldWork+workPotential out.cold.forest≤workPotential q.forest+30*xs.length := by
  induction xs generalizing s q with
  | nil => exact ⟨ok,covered,cold,NativeSoftBodyFusedLedger.idle s,le_rfl,by simp [accept],by simp [accept]⟩
  | cons v xs ih =>
    let one := NativeSoftBodyFirstProxy.resting owners headers dir cur s v.ticket v.price
    let next := route dir cur one.state q v.ticket
    let tail := accept owners headers dir cur xs one.state next.cold
    obtain ⟨valid,paid,scanned⟩ := NativeSoftBodyFirstProxy.checked owners headers dir cur s ok v.ticket v.price
    have cov := NativeSoftBodyWarmCoverage.offered owners headers dir cur s ok covered v.ticket v.price
    obtain ⟨cq,tags,price⟩ := routed dir cur one.state q cold v.ticket
    obtain ⟨final,complete,live,bill,forwarded,reads,heap⟩ := ih one.state next.cold valid cov cq
    have oneForward : next.forward.toList.length≤1 := by cases next.forward <;> first | exact (by decide : 0≤1) | exact (by decide : 1≤1)
    change tail.forward.length≤xs.length at forwarded
    change tail.dispatchChecks≤7*xs.length at reads
    change one.checks≤4 at scanned
    change next.checks≤3 at tags
    change next.heapWork+workPotential next.cold.forest≤workPotential q.forest+30 at price
    change tail.coldWork+workPotential tail.cold.forest≤workPotential next.cold.forest+30*xs.length at heap
    refine ⟨final,complete,live,NativeSoftBodyFusedLedger.compose paid bill,?_,?_,?_⟩
    · change (next.forward.toList++tail.forward).length≤xs.length+1
      rw [List.length_append];omega
    · change one.checks+next.checks+tail.dispatchChecks≤7*(xs.length+1)
      omega
    · change next.heapWork+tail.coldWork+workPotential tail.cold.forest≤workPotential q.forest+30*(xs.length+1)
      omega

/-- This address was seen at an actual donor position, with a readable
warm proxy or a cold queue handle, on the step that accepted its price. -/
def AtOwner (x : Fin n) (state : State n m) (q : Queue m ℝ) :=
  ∃i,state.world.donors.position.get x=some i ∧
    (((dir.rows.get i).depth≤cur.previous ∧ (state.master.slots.get i).isSome=true) ∨
     (cur.previous<(dir.rows.get i).depth ∧ (q.key.get i).isSome=true))

theorem located (s : State n m) (q : Queue m ℝ) (ok : NativeWarmMaster.Valid q) (x : Fin n) :
    let next := route dir cur s q x
    next.forward=some x ∨ AtOwner dir cur x s next.cold := by
  cases pos : s.world.donors.position.get x with
  | none => exact Or.inl (by simp [route,pos])
  | some i =>
    by_cases warm : (dir.rows.get i).depth≤cur.previous
    · by_cases slot : (s.master.slots.get i).isSome=true
      · exact Or.inr ⟨i,pos,Or.inl ⟨warm,slot⟩⟩
      · exact Or.inl (by simp [route,pos,warm,slot])
    · cases least : NativeWarmInstall.minimum (s.world.donors.bins.get i) with
      | none => exact Or.inl (by simp [route,pos,warm,least])
      | some v =>
        refine Or.inr ⟨i,pos,Or.inr ⟨Nat.lt_of_not_ge warm,?_⟩⟩
        have cell := (lowered q ok i v).2.2 i
        simp only [route,pos,if_neg warm,least,cell,if_pos rfl,ite_true,Option.isSome_some]

/-- A proof-only trace follows the same processed prefix as the runtime
fold. It remembers the time of acceptance even if the ticket later moves. -/
def Accepted (x : Fin n) : List (Offer n) → State n m → Queue m ℝ → Prop
  | [],_,_ => False
  | e::xs,s,q =>
    let one := NativeSoftBodyFirstProxy.resting owners headers dir cur s e.ticket e.price
    let next := route dir cur one.state q e.ticket
    (e.ticket=x ∧ AtOwner dir cur x one.state next.cold) ∨ Accepted x xs one.state next.cold

theorem supplied (e : Offer n) (xs : List (Offer n)) (s : State n m) (q : Queue m ℝ)
    (valid : NativeWarmMaster.Valid q) (submitted : e∈xs) :
    e.ticket∈(accept owners headers dir cur xs s q).forward ∨ Accepted owners headers dir cur e.ticket xs s q := by
  induction xs generalizing s q with
  | nil => simp at submitted
  | cons a xs ih =>
    let one := NativeSoftBodyFirstProxy.resting owners headers dir cur s a.ticket a.price
    let next := route dir cur one.state q a.ticket
    change e.ticket∈next.forward.toList++(accept owners headers dir cur xs one.state next.cold).forward ∨
      (a.ticket=e.ticket ∧ AtOwner dir cur e.ticket one.state next.cold) ∨
      Accepted owners headers dir cur e.ticket xs one.state next.cold
    rcases List.mem_cons.mp submitted with eq|later
    · subst e
      rcases located dir cur one.state q valid a.ticket with sent|held
      · left;apply List.mem_append_left
        change a.ticket∈next.forward.toList
        change next.forward=some a.ticket at sent
        simp [sent]
      · exact Or.inr (Or.inl ⟨rfl,held⟩)
    · rcases ih one.state next.cold (routed dir cur one.state q valid a.ticket).1 later with sent|held
      · exact Or.inl (List.mem_append_right _ sent)
      · exact Or.inr (Or.inr held)

structure RoutedActive (n m : Nat) where
  state : Suspended n m
  moved : List (NativeSoftBodyOnlineOwner.Vote n)
  forward : List (Offer n)
  checks : Nat

def receive : List (Offer n) → Suspended n m → RoutedActive n m
  | [],s => ⟨s,[],[],0⟩
  | x::xs,s =>
    let one := NativeSoftBodyFirstProxy.suspended s x
    let rest := receive xs one.1
    ⟨rest.state,one.2.1.toList++rest.moved,one.2.2.toList++rest.forward,1+rest.checks⟩

theorem active (xs : List (Offer n)) (s : Suspended n m) :
    let out := receive xs s
    out.state.pending.detached=s.pending.detached ∧ out.checks=xs.length ∧ out.forward.length+out.moved.length≤xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons v vs ih =>
    let one := NativeSoftBodyFirstProxy.suspended s v
    let rest := receive vs one.1
    obtain ⟨held,checks,words⟩ := ih one.1
    have bound : one.2.1.toList.length+one.2.2.toList.length≤1 := by
      unfold one NativeSoftBodyFirstProxy.suspended
      split
      · change (NativeSoftBodyMatchedDonor.offer s.target s.pending v).2.toList.length+0≤1
        cases (NativeSoftBodyMatchedDonor.offer s.target s.pending v).2 <;>
          first | exact (by decide : 0≤1) | exact (by decide : 1≤1)
      · exact (by decide : 0+1≤1)
    change rest.checks=vs.length at checks
    refine ⟨held.trans (NativeSoftBodyFirstProxy.active s v),by change 1+rest.checks=vs.length+1;omega,?_⟩
    change (one.2.2.toList++rest.forward).length+(one.2.1.toList++rest.moved).length≤vs.length+1
    rw [List.length_append,List.length_append]
    change rest.forward.length+rest.moved.length≤vs.length at words
    omega

variable {T A : Type} (addr : Addressing T n) (ports : ClosedPhysicalRoot.Ports A T)

structure Served (n m b : Nat) extends Batch n m where
  inbox : NativeSoftBodyPending.Bank n b

def raw (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (store : Storage n ℝ≥0) (test : Fin n→ℝ→Bool)
    (s : State n m) (q : Queue m ℝ) : Served n m b :=
  let ready := NativeSoftBodyNotifications.flush inbox body store
  let xs := ready.1.map fun e => (⟨e.1,ports.adjust (addr.decode e.1) e.2,test⟩ : Offer n)
  ⟨accept owners headers dir cur xs s q,ready.2⟩

theorem consumed (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (store : Storage n ℝ≥0) (test : Fin n→ℝ→Bool)
    (s : State n m) (q : Queue m ℝ) :
    let out := raw owners headers dir cur addr ports inbox body store test s q
    out.toBatch=accept owners headers dir cur (NativeSoftBodyExpiryGate.quotes addr ports inbox body store test) s q ∧
      out.inbox=(NativeSoftBodyPending.take inbox body).2 := ⟨rfl,rfl⟩

theorem readCount (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (store : Storage n ℝ≥0) (test : Fin n→ℝ→Bool) :
    (NativeSoftBodyExpiryGate.quotes addr ports inbox body store test).length≤(inbox.pending.get body).length := by
  simp only [NativeSoftBodyExpiryGate.quotes,List.length_map,NativeSoftBodyNotifications.flush,NativeSoftBodyPending.take]
  exact List.length_filterMap_le ..

theorem charged (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (store : Storage n ℝ≥0) (test : Fin n→ℝ→Bool)
    (s : State n m) (q : Queue m ℝ) (ok : Sound dir.rows s) (cov : Covered owners headers dir cur none s)
    (cold : NativeWarmMaster.Valid q) :
    let out := raw owners headers dir cur addr ports inbox body store test s q
    let reads := (inbox.pending.get body).length
    out.bill.work+out.dispatchChecks+out.coldWork+reads+NativeSoftBodyFusedDonor.potential out.warm+
      workPotential out.cold.forest+771*out.bill.restored+1294*NativeBodyDonors.treeCharge s.world≤
      NativeSoftBodyFusedDonor.potential s+workPotential q.forest+out.bill.allow m+
      1294*NativeBodyDonors.treeCharge out.warm.world+38*reads := by
  let xs := NativeSoftBodyExpiryGate.quotes addr ports inbox body store test
  let out := accept owners headers dir cur xs s q
  obtain ⟨_,_,_,receipt,_,branches,heap⟩ := measured owners headers dir cur xs s q ok cov cold
  have count : xs.length≤(inbox.pending.get body).length := readCount addr ports inbox body store test
  have paid := receipt.paid
  change out.bill.work+NativeSoftBodyFusedDonor.potential out.warm+771*out.bill.restored+1294*NativeBodyDonors.treeCharge s.world≤
    NativeSoftBodyFusedDonor.potential s+out.bill.allow m+1294*NativeBodyDonors.treeCharge out.warm.world at paid
  change out.dispatchChecks≤7*xs.length at branches
  change out.coldWork+workPotential out.cold.forest≤workPotential q.forest+30*xs.length at heap
  change out.bill.work+out.dispatchChecks+out.coldWork+(inbox.pending.get body).length+NativeSoftBodyFusedDonor.potential out.warm+
    workPotential out.cold.forest+771*out.bill.restored+1294*NativeBodyDonors.treeCharge s.world≤
    NativeSoftBodyFusedDonor.potential s+workPotential q.forest+out.bill.allow m+
      1294*NativeBodyDonors.treeCharge out.warm.world+38*(inbox.pending.get body).length
  omega

end UndirectedSSSP.NativeSoftBodySparseOffers
