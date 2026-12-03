import SSSP.RawRetirement
import RealWeights
import HeapOfferReadiness
import HeapDeleteCost

/-! A direct-address multisource Dijkstra sweep over one body's dense
vertices. The handled queue stores exactly the unretired finite raw keys. -/

namespace UndirectedSSSP.HandledBodyDijkstra

open HandledHeap (Queue)
open HeapDegreeHistory (Certified bucketCapacity)
open scoped NNReal BigOperators

variable {n : Nat} {D : Type u}

structure State (n : Nat) (D : Type u) where
  raw : Vector (Option D) n
  done : Vector (Option D) n
  queue : Queue n D

def State.bank (s : State n D) : RawRetirement.Bank (Fin n) D := ⟨s.raw.get,s.done.get⟩

def State.pending (s : State n D) (x : Fin n) : Option D :=
  if s.done.get x = none then s.raw.get x else none

private def put (a : Vector A n) (x : Fin n) (v : A) : Vector A n := a.set x.val v x.isLt

@[simp] private theorem get_put (a : Vector A n) (x y : Fin n) (v : A) :
    (put a x v).get y = if y = x then v else a.get y := by
  by_cases same : y = x
  · subst y
    exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · have diff : x.val ≠ y.val := fun eq => same (Fin.ext eq.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt diff

def blank (n : Nat) (D : Type u) : State n D :=
  ⟨Vector.replicate n none,Vector.replicate n none,HandledHeap.blank n D⟩

private def save (s : State n D) (x : Fin n) (p : D) : State n D :=
  {s with raw := put s.raw x (some p)}

section Ordered

variable [LinearOrder D]

structure Good (s : State n D) : Prop where
  heap : HeapOfferReadiness.Invariant s.queue
  history : Certified s.queue.forest
  keys : ∀ x, s.queue.key.get x = s.pending x

theorem blank_good (n : Nat) (D : Type u) [LinearOrder D] : Good (blank n D) := by
  refine ⟨HeapOfferReadiness.blank_invariant n D,HeapDegreeHistory.empty_certified n,?_⟩
  intro x
  simp [blank,HandledHeap.blank,State.pending,Vector.get]

/-- Raw writes survive even at retired targets. The heap changes only when
a smaller key is accepted at a live target. -/
def offer (s : State n D) (x : Fin n) (p : D) : State n D × Nat :=
  match s.raw.get x with
  | none =>
    let next := save s x p
    if s.done.get x = none then ({next with queue := HandledHeap.insert s.queue x p},0) else (next,0)
  | some old =>
    if p < old then
      let next := save s x p
      if s.done.get x = none then
        let down := HandledHeap.decrease s.queue x p
        ({next with queue := down.1},down.2)
      else (next,0)
    else (s,0)

@[simp] theorem offer_done (s : State n D) (x : Fin n) (p : D) :
    (offer s x p).1.done = s.done := by
  cases raw : s.raw.get x with
  | none => by_cases openSite : s.done.get x = none <;> simp [offer,save,raw,openSite]
  | some old =>
    by_cases improves : p < old <;> by_cases openSite : s.done.get x = none <;>
      simp [offer,save,raw,improves,openSite]

private theorem saved_keys {s : State n D} (good : Good s) (x : Fin n) (p : D) (q : Queue n D)
    (heapRead : ∀ y, q.key.get y = if y = x then (save s x p).pending x else s.queue.key.get y) :
    ∀ y, ({save s x p with queue := q} : State n D).queue.key.get y =
      ({save s x p with queue := q} : State n D).pending y := by
  intro y
  change q.key.get y = (save s x p).pending y
  rw [heapRead]
  by_cases same : y = x
  · simp [same]
  · simpa [save,State.pending,same] using good.keys y

theorem offer_good {s : State n D} (good : Good s) (x : Fin n) (p : D) : Good (offer s x p).1 := by
  have closed (no : s.done.get x ≠ none) : Good (save s x p) := by
    refine ⟨good.heap,good.history,saved_keys good x p s.queue ?_⟩
    intro y
    by_cases eq : y = x
    · subst y
      simpa [State.pending,save,no] using good.keys x
    · simp [eq]
  cases raw : s.raw.get x with
  | none =>
    by_cases openSite : s.done.get x = none
    · have noKey : s.queue.key.get x = none := by simpa [State.pending,openSite,raw] using good.keys x
      have fresh : s.queue.forest.live.get x = false := Bool.eq_false_iff.mpr (by
        intro live
        obtain ⟨z,key⟩ := (good.heap.keyLive x).mp live
        simp [noKey] at key)
      simp only [offer,raw,ite_eq_left openSite]
      refine ⟨HeapOfferReadiness.insert_invariant good.heap x p fresh,
        good.history.insert x good.heap.parents fresh,saved_keys good x p _ ?_⟩
      intro y
      change (put s.queue.key x (some p)).get y = if y = x then (save s x p).pending x else s.queue.key.get y
      simp [save,State.pending,openSite]
    · simpa only [offer,raw,ite_eq_right openSite] using closed openSite
  | some old =>
    by_cases improves : p < old
    · by_cases openSite : s.done.get x = none
      · have key : s.queue.key.get x = some old := by simpa [State.pending,openSite,raw] using good.keys x
        have live : s.queue.forest.live.get x = true := (good.heap.keyLive x).mpr ⟨old,key⟩
        simp only [offer,raw,ite_eq_left improves,ite_eq_left openSite]
        refine ⟨HeapOfferReadiness.decrease_invariant good.heap x old p live key improves.le,
          good.history.decrease x p good.heap.parents live,saved_keys good x p _ ?_⟩
        intro y
        change (put s.queue.key x (some p)).get y = if y = x then (save s x p).pending x else s.queue.key.get y
        simp [save,State.pending,openSite]
      · simpa only [offer,raw,ite_eq_left improves,ite_eq_right openSite] using closed openSite
    · simpa only [offer,raw,ite_eq_right improves] using good

theorem offer_credit {s : State n D} (good : Good s) (x : Fin n) (p : D) :
    (offer s x p).2 + HandledHeap.potential (offer s x p).1.queue.forest ≤
      HandledHeap.potential s.queue.forest + 4 := by
  cases raw : s.raw.get x with
  | none =>
    by_cases openSite : s.done.get x = none
    · have noKey : s.queue.key.get x = none := by simpa [State.pending,openSite,raw] using good.keys x
      have fresh : s.queue.forest.live.get x = false := Bool.eq_false_iff.mpr (by
        intro live
        obtain ⟨z,key⟩ := (good.heap.keyLive x).mp live
        simp [noKey] at key)
      simp [offer,raw,openSite,HandledHeap.insert,HandledHeap.insertRoot_credit _ _ fresh]
    · simp [offer,save,raw,openSite]
  | some old =>
    by_cases improves : p < old
    · by_cases openSite : s.done.get x = none
      · have key : s.queue.key.get x = some old := by simpa [State.pending,openSite,raw] using good.keys x
        have live : s.queue.forest.live.get x = true := (good.heap.keyLive x).mpr ⟨old,key⟩
        simpa [offer,raw,improves,openSite] using HandledHeap.decrease_credit s.queue x p good.heap.parents live
      · simp [offer,save,raw,improves,openSite]
    · simp [offer,raw,improves]

structure Popped (n : Nat) (D : Type u) where
  site : Fin n
  price : D
  state : State n D

def pop (s : State n D) : Option (Popped n D) :=
  (HeapDeleteMin.deleteMin s.queue (bucketCapacity n)).map fun hit =>
    ⟨hit.handle,hit.weight,{s with done := put s.done hit.handle (some hit.weight),queue := hit.remaining}⟩

theorem pop_none {s : State n D} (good : Good s) (absent : pop s = none) : ∀ x, s.pending x = none := by
  have least := good.heap.minimum
  cases selected : s.queue.minimum with
  | none =>
    rw [selected] at least
    intro x
    exact (good.keys x).symm.trans (least x)
  | some x =>
    rw [selected] at least
    obtain ⟨p,key,_⟩ := least
    simp [pop,HeapDeleteMin.deleteMin,selected,key] at absent

theorem pop_properties {s : State n D} (good : Good s) {hit : Popped n D} (got : pop s = some hit) :
    Good hit.state ∧ s.pending hit.site = some hit.price ∧
      (∀ x d, s.pending x = some d → hit.price ≤ d) ∧
      hit.state.raw = s.raw ∧ hit.state.done = put s.done hit.site (some hit.price) ∧
      s.queue.minimum = some hit.site ∧
      hit.state.queue = HeapDeleteMin.finish s.queue hit.site (bucketCapacity n) := by
  have least := good.heap.minimum
  cases selected : s.queue.minimum with
  | none => simp [pop,HeapDeleteMin.deleteMin,selected] at got
  | some x =>
    rw [selected] at least
    obtain ⟨p,key,minimum⟩ := least
    let q := HeapDeleteMin.finish s.queue x (bucketCapacity n)
    have isHit : (⟨x,p,{s with done := put s.done x (some p),queue := q}⟩ : Popped n D) = hit := by
      simpa [pop,HeapDeleteMin.deleteMin,selected,key,q] using got
    subst hit
    refine ⟨?_,(good.keys x).symm.trans key,?_,rfl,rfl,rfl,rfl⟩
    · refine ⟨HeapOfferReadiness.finish_invariant good.heap x selected (bucketCapacity n),
        good.history.finish x (bucketCapacity n) (good.heap.minRoot x selected) good.heap.parents
          good.heap.ordered good.heap.keyLive,?_⟩
      intro y
      change (HeapDeleteMin.remainingKeys s.queue x).get y =
        if (put s.done x (some p)).get y = none then s.raw.get y else none
      rw [HeapDeleteMin.remainingKey,get_put]
      by_cases same : y = x <;> simp [same,good.keys,State.pending]
    · intro y d stored
      exact minimum y d ((good.keys y).trans stored)

theorem pop_live {s : State n D} (good : Good s) {hit : Popped n D} (got : pop s = some hit) :
    s.done.get hit.site = none := by
  have finite := (pop_properties good got).2.1
  by_contra settled
  simp [State.pending,settled] at finite

private def improve (old : Option D) (p : D) : Option D :=
  match old with
  | none => some p
  | some q => if p < q then some p else some q

private theorem offer_raw (s : State n D) (x y : Fin n) (p : D) :
    (offer s x p).1.raw.get y = if y = x then improve (s.raw.get y) p else s.raw.get y := by
  by_cases same : y = x
  · subst y
    cases raw : s.raw.get x with
    | none => by_cases openSite : s.done.get x = none <;> simp [offer,save,raw,openSite,improve]
    | some old =>
      by_cases lower : p < old <;> by_cases openSite : s.done.get x = none <;>
        simp [offer,save,raw,lower,openSite,improve]
  · cases raw : s.raw.get x with
    | none => by_cases openSite : s.done.get x = none <;> simp [offer,save,raw,openSite,same]
    | some old =>
      by_cases lower : p < old <;> by_cases openSite : s.done.get x = none <;>
        simp [offer,save,raw,lower,openSite,same]

private def seedOne (seed : Fin n → Option D) (x : Fin n) (s : State n D) : State n D :=
  match seed x with
  | none => s
  | some p => (offer s x p).1

private theorem seedOne_good (seed : Fin n → Option D) (x : Fin n) {s : State n D} (good : Good s) :
    Good (seedOne seed x s) := by
  cases entry : seed x with
  | none => simpa [seedOne,entry] using good
  | some p => simpa [seedOne,entry] using offer_good good x p

private theorem seedOne_raw (seed : Fin n → Option D) (x y : Fin n) (s : State n D)
    (empty : s.raw.get x = none) : (seedOne seed x s).raw.get y =
      if y = x then seed x else s.raw.get y := by
  cases entry : seed x with
  | none => by_cases same : y = x <;> simp [seedOne,entry,same,empty]
  | some p =>
    simp only [seedOne,entry,offer_raw]
    split
    · rename_i same
      simp [same,empty,improve]
    · rfl

@[simp] private theorem seedOne_done (seed : Fin n → Option D) (x : Fin n) (s : State n D) :
    (seedOne seed x s).done = s.done := by cases entry : seed x <;> simp [seedOne,entry]

private def seedScan (seed : Fin n → Option D) (sites : List (Fin n)) (s : State n D) : State n D :=
  sites.foldl (fun q x => seedOne seed x q) s

private theorem seedScan_props (seed : Fin n → Option D) (sites : List (Fin n)) {s : State n D} (good : Good s)
    (unique : sites.Nodup) (empty : ∀ x∈sites, s.raw.get x = none) :
    let next := seedScan seed sites s
    Good next ∧ next.done = s.done ∧ ∀ y, next.raw.get y = if y ∈ sites then seed y else s.raw.get y := by
  induction sites generalizing s with
  | nil => exact ⟨good,rfl,by simp [seedScan]⟩
  | cons x xs ih =>
    obtain ⟨absent,tailUnique⟩ := List.nodup_cons.mp unique
    let start := seedOne seed x s
    have before := empty x (by simp)
    have tailEmpty (y : Fin n) (mem : y ∈ xs) : start.raw.get y = none := by
      have other : y ≠ x := fun eq => absent (eq ▸ mem)
      simpa [start,seedOne_raw _ _ _ _ before,other] using empty y (List.mem_cons_of_mem _ mem)
    obtain ⟨ready,done,raw⟩ := ih (seedOne_good seed x good) tailUnique tailEmpty
    refine ⟨ready,done.trans (seedOne_done seed x s),?_⟩
    intro y
    change (seedScan seed xs start).raw.get y = _
    rw [raw y,show start.raw.get y = _ from seedOne_raw seed x y s before]
    by_cases same : y = x <;> by_cases present : y ∈ xs <;> simp [List.mem_cons,same,present,absent]

/-- Visit each dense address once to install the finite exterior seeds. -/
def seeded (seed : Fin n → Option D) : State n D := seedScan seed (List.finRange n) (blank n D)

theorem seeded_spec (seed : Fin n → Option D) : Good (seeded seed) ∧
    (seeded seed).raw.get = seed ∧ (seeded seed).done.get = fun _ => none := by
  obtain ⟨good,done,raw⟩ := seedScan_props seed (List.finRange n) (blank_good n D) (List.nodup_finRange n)
    (fun x _ => by simp [blank,Vector.get])
  refine ⟨good,funext (fun x => by simpa [seeded] using raw x),funext ?_⟩
  intro x
  change (seedScan seed (List.finRange n) (blank n D)).done.get x = none
  rw [done]
  simp [blank,Vector.get]

section Add

variable [Add D]

def relax (p : D) (row : List (Fin n × D)) (s : State n D) : State n D :=
  row.foldl (fun q e => (offer q e.1 (p+e.2)).1) s

theorem relax_good (p : D) (row : List (Fin n × D)) {s : State n D} (good : Good s) :
    Good (relax p row s) := by
  induction row generalizing s with
  | nil => exact good
  | cons e rest ih => exact ih (offer_good good e.1 (p+e.2))

@[simp] theorem relax_done (p : D) (row : List (Fin n × D)) (s : State n D) :
    (relax p row s).done = s.done := by
  induction row generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change (relax p rest (offer s e.1 (p+e.2)).1).done = _
    rw [ih,offer_done]

def step (rows : Fin n → List (Fin n × D)) (s : State n D) : Option (Popped n D) :=
  (pop s).map fun hit => {hit with state := relax hit.price (rows hit.site) hit.state}

def run (rows : Fin n → List (Fin n × D)) : Nat → State n D → State n D
  | 0,s => s
  | fuel+1,s => match step rows s with
    | none => s
    | some hit => run rows fuel hit.state

/-- Dense optional-seed Dijkstra. There is at most one extraction per site. -/
def solve (rows : Fin n → List (Fin n × D)) (seed : Fin n → Option D) : Vector (Option D) n :=
  (run rows n (seeded seed)).done

theorem step_pop {rows : Fin n → List (Fin n × D)} {s : State n D} {hit : Popped n D}
    (got : step rows s = some hit) :
    ∃ retired, pop s = some retired ∧ hit.site = retired.site ∧ hit.price = retired.price ∧
      hit.state = relax retired.price (rows retired.site) retired.state := by
  cases removed : pop s with
  | none => simp [step,removed] at got
  | some retired =>
    have result : {retired with state := relax retired.price (rows retired.site) retired.state} = hit := by
      simpa [step,removed] using got
    subst hit
    exact ⟨retired,rfl,rfl,rfl,rfl⟩

theorem step_done {rows : Fin n → List (Fin n × D)} {s : State n D} (good : Good s) {hit : Popped n D}
    (got : step rows s = some hit) :
    Good hit.state ∧ s.done.get hit.site = none ∧ hit.state.done = put s.done hit.site (some hit.price) := by
  obtain ⟨retired,popped,site,price,state⟩ := step_pop got
  rw [site,price,state]
  have physical := pop_properties good popped
  exact ⟨relax_good _ _ physical.1,pop_live good popped,by simp [physical.2.2.2.2.1]⟩

private def unretired (s : State n D) : Finset (Fin n) := Finset.univ.filter fun x => s.done.get x = none

private theorem step_unretired {rows : Fin n → List (Fin n × D)} {s : State n D} (good : Good s)
    {hit : Popped n D} (got : step rows s = some hit) :
    unretired hit.state = (unretired s).erase hit.site ∧ hit.site ∈ unretired s := by
  obtain ⟨_,live,marked⟩ := step_done good got
  refine ⟨?_,by simp [unretired,live]⟩
  ext y
  simp only [unretired,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,marked,get_put]
  by_cases same : y = hit.site <;> simp [same]

theorem run_good (rows : Fin n → List (Fin n × D)) (fuel : Nat) {s : State n D} (good : Good s) :
    Good (run rows fuel s) := by
  induction fuel generalizing s with
  | zero => exact good
  | succ fuel ih =>
    cases got : step rows s with
    | none => simpa only [run,got] using good
    | some hit => simpa only [run,got] using ih (step_done good got).1

theorem run_drained (rows : Fin n → List (Fin n × D)) (fuel : Nat) {s : State n D} (good : Good s)
    (enough : (unretired s).card ≤ fuel) : ∀ x, (run rows fuel s).pending x = none := by
  induction fuel generalizing s with
  | zero =>
    intro x
    have contains : x ∉ unretired s := Finset.card_eq_zero.mp (Nat.le_zero.mp enough) ▸ (by simp)
    have closed : s.done.get x ≠ none := by simpa [unretired] using contains
    simp [run,State.pending,closed]
  | succ fuel ih =>
    cases got : step rows s with
    | none =>
      have absent : pop s = none := by simpa [step] using got
      simpa only [run,got] using pop_none good absent
    | some hit =>
      obtain ⟨sites,member⟩ := step_unretired good got
      have left : (unretired hit.state).card ≤ fuel := by
        rw [sites,Finset.card_erase_of_mem member]
        omega
      simpa only [run,got] using ih (step_done good got).1 left

theorem solve_drained (rows : Fin n → List (Fin n × D)) (seed : Fin n → Option D) :
    ∀ x, (run rows n (seeded seed)).pending x = none :=
  run_drained rows n (seeded_spec seed).1 (by simpa using Finset.card_le_univ (unretired (seeded seed)))

private def credit (s : State n D) : Nat := HeapDeleteCost.workPotential s.queue.forest

private def offerWork (s : State n D) (x : Fin n) (p : D) : Nat :=
  1 + (s.raw.get x).isSome.toNat + (offer s x p).2

omit [Add D] in
private theorem offerWork_amortized {s : State n D} (good : Good s) (x : Fin n) (p : D) :
    offerWork s x p + credit (offer s x p).1 ≤ credit s + 30 := by
  have paid := HeapDeleteCost.scale_credit (offer_credit good x p)
  change (offer s x p).2 + credit (offer s x p).1 ≤ credit s + 7*4 at paid
  have comparison : (s.raw.get x).isSome.toNat ≤ 1 := by cases s.raw.get x <;> simp
  unfold offerWork
  omega

private def seedWork (seed : Fin n → Option D) : List (Fin n) → State n D → Nat
  | [],_ => 0
  | x::xs,s =>
    1 + ((seed x).map (offerWork s x)).getD 0 + seedWork seed xs (seedOne seed x s)

omit [Add D] in
private theorem seedWork_amortized (seed : Fin n → Option D) (sites : List (Fin n))
    {s : State n D} (good : Good s) :
    seedWork seed sites s + credit (seedScan seed sites s) ≤ credit s + 31*sites.length := by
  induction sites generalizing s with
  | nil => simp [seedWork,seedScan]
  | cons x xs ih =>
    have rest := ih (seedOne_good seed x good)
    change 1 + ((seed x).map (offerWork s x)).getD 0 + seedWork seed xs (seedOne seed x s) +
      credit (seedScan seed xs (seedOne seed x s)) ≤ credit s + 31*(xs.length+1)
    cases entry : seed x with
    | none =>
      simp [seedOne,entry] at rest ⊢
      omega
    | some p =>
      have first := offerWork_amortized good x p
      simp only [seedOne,entry,Option.map_some,Option.getD_some] at rest ⊢
      omega

private def relaxWork (p : D) : List (Fin n × D) → State n D → Nat
  | [],_ => 0
  | (x,w)::ws,s => offerWork s x (p+w) + relaxWork p ws (offer s x (p+w)).1

private theorem relaxWork_amortized (p : D) (row : List (Fin n × D))
    {s : State n D} (good : Good s) :
    relaxWork p row s + credit (relax p row s) ≤ credit s + 30*row.length := by
  induction row generalizing s with
  | nil => simp [relaxWork,relax]
  | cons edge es ih =>
    obtain ⟨x,w⟩ := edge
    have first := offerWork_amortized good x (p+w)
    have rest := ih (offer_good good x (p+w))
    change offerWork s x (p+w) + relaxWork p es (offer s x (p+w)).1 +
      credit (relax p es (offer s x (p+w)).1) ≤ credit s + 30*(es.length+1)
    omega

omit [Add D] in
private theorem popWork_amortized {s : State n D} (good : Good s) {hit : Popped n D} (got : pop s = some hit) :
    HeapDeleteCost.actualDeleteWork s.queue hit.site (bucketCapacity n) + credit hit.state ≤
      credit s + (16*bucketCapacity n+3) := by
  have facts := pop_properties good got
  have roots := good.heap.ready hit.site facts.2.2.2.2.2.1
  have bounded : (HandledHeap.liveSet s.queue.forest).card ≤ n := by
    simpa using Finset.card_le_univ (HandledHeap.liveSet s.queue.forest)
  have work := HeapDeleteCost.actualDeleteWork_amortized roots good.history (bucketCapacity n) bounded (le_refl _)
  simpa only [credit,facts.2.2.2.2.2.2,Nat.add_assoc] using work

/-- Follow the actual pop and row-relaxation sequence. Each successful
extraction counts the original row scan and the real queue work. -/
def runWork (rows : Fin n → List (Fin n × D)) : Nat → State n D → Nat
  | 0,_ => 1
  | fuel+1,s => match pop s with
    | none => 1
    | some hit =>
      1 + HeapDeleteCost.actualDeleteWork s.queue hit.site (bucketCapacity n) + (rows hit.site).length +
        relaxWork hit.price (rows hit.site) hit.state + runWork rows fuel (relax hit.price (rows hit.site) hit.state)

private def rowDebt (rows : Fin n → List (Fin n × D)) (s : State n D) : Nat :=
  ∑ x ∈ unretired s, (rows x).length

private theorem runWork_amortized (rows : Fin n → List (Fin n × D)) (fuel : Nat) {s : State n D} (good : Good s) :
    runWork rows fuel s + credit (run rows fuel s) + 31*rowDebt rows (run rows fuel s) ≤
      credit s + 31*rowDebt rows s + (16*bucketCapacity n+4)*fuel + 1 := by
  induction fuel generalizing s with
  | zero => simp [run,runWork,Nat.add_comm,Nat.add_assoc]
  | succ fuel ih =>
    cases popped : pop s with
    | none =>
      simp only [run,step,popped,Option.map_none,runWork,Nat.mul_succ]
      omega
    | some hit =>
      let after := relax hit.price (rows hit.site) hit.state
      let advanced : Popped n D := {hit with state := after}
      have got : step rows s = some advanced := by simp [step,popped,advanced,after]
      have goodAfter : Good after := (step_done good got).1
      obtain ⟨remaining,member⟩ := step_unretired good got
      have cutDebt : rowDebt rows after + (rows hit.site).length = rowDebt rows s := by
        change unretired after = (unretired s).erase hit.site at remaining
        unfold rowDebt
        rw [remaining,Finset.sum_erase_add _ _ member]
      have removedPaid := popWork_amortized good popped
      have relaxPaid := relaxWork_amortized hit.price (rows hit.site) (pop_properties good popped).1
      change relaxWork hit.price (rows hit.site) hit.state + credit after ≤ _ at relaxPaid
      have rest := ih goodAfter
      simp only [run,got,runWork,popped,Nat.mul_succ]
      change 1 + HeapDeleteCost.actualDeleteWork s.queue hit.site (bucketCapacity n) + (rows hit.site).length +
        relaxWork hit.price (rows hit.site) hit.state + runWork rows fuel after + credit (run rows fuel after) +
        31*rowDebt rows (run rows fuel after) ≤ credit s + 31*rowDebt rows s +
          ((16*bucketCapacity n+4)*fuel + (16*bucketCapacity n+4)) + 1
      omega

/-- All array initialization and seed iteration are linear in local
addresses. Rows are charged at most once, when their tail retires. -/
def solveWork (rows : Fin n → List (Fin n × D)) (seed : Fin n → Option D) : Nat :=
  11*n + seedWork seed (List.finRange n) (blank n D) + runWork rows n (seeded seed)

theorem solveWork_le (rows : Fin n → List (Fin n × D)) (seed : Fin n → Option D) :
    solveWork rows seed ≤ 31*(∑ x : Fin n, (rows x).length) + (16*bucketCapacity n+46)*n + 1 := by
  have emptyCredit : credit (blank n D) = 0 := by
    change 7 * (∑ x : Fin n,
      if (Vector.replicate n false).get x then
        (if ((Vector.replicate n (none : Option (Fin n))).get x).isNone then 1 else 0) +
          (if (Vector.replicate n false).get x then 2 else 0) else 0) = 0
    simp [Vector.get]
  have total : unretired (seeded seed) = Finset.univ := by
    ext x
    simp [unretired,congrFun (seeded_spec seed).2.2 x]
  have start := seedWork_amortized seed (List.finRange n) (blank_good n D)
  change seedWork seed (List.finRange n) (blank n D) + credit (seeded seed) ≤
    credit (blank n D) + 31*(List.finRange n).length at start
  rw [emptyCredit,List.length_finRange] at start
  have work := runWork_amortized rows n (seeded_spec seed).1
  simp only [rowDebt,total] at work
  unfold solveWork
  rw [show 16*bucketCapacity n+46 = (16*bucketCapacity n+4)+42 by omega,Nat.add_mul]
  omega

end Add

end Ordered

noncomputable section Real

open RawRetirement (MinimumSpec)

theorem offer_bank (s : State n ℝ≥0) (x : Fin n) (p : ℝ≥0) :
    (offer s x p).1.bank.raw = RawRetirement.write s.bank.raw x p := by
  funext y
  rw [show (offer s x p).1.bank.raw y = _ from offer_raw s x y p]
  by_cases same : y = x
  · subst y
    simp only [RawRetirement.write,State.bank,ite_true]
    cases old : s.raw.get x with
    | none => simp [improve,RawRetirement.improved]
    | some q =>
      by_cases lower : p < q
      · simp [improve,RawRetirement.improved,lower,not_le_of_gt lower]
      · simp [improve,RawRetirement.improved,lower,le_of_not_gt lower]
  · simp [RawRetirement.write,State.bank,same]

theorem relax_bank (p : ℝ≥0) (row : List (Fin n × ℝ≥0)) (s : State n ℝ≥0) :
    (relax p row s).bank.raw = RawRetirement.relax s.bank.raw p row := by
  induction row generalizing s with
  | nil => rfl
  | cons edge rest ih =>
    obtain ⟨x,w⟩ := edge
    change (relax p rest (offer s x (p+w)).1).bank.raw = _
    rw [ih,offer_bank]
    rfl

/-- Heap tie choices satisfy the same mathematical minimum specification.
The two direct-address banks implement the original retirement exactly. -/
theorem step_spec {rows : Fin n → List (Fin n × ℝ≥0)} {s : State n ℝ≥0} (good : Good s)
    {hit : Popped n ℝ≥0} (got : step rows s = some hit) :
    MinimumSpec s.pending (List.finRange n) (some (hit.site,hit.price)) ∧
      hit.state.bank = RawRetirement.retire s.bank rows hit.site hit.price := by
  obtain ⟨retired,popped,site,price,state⟩ := step_pop got
  rw [site,price,state]
  have facts := pop_properties good popped
  refine ⟨⟨List.mem_finRange _,facts.2.1,fun y _ => facts.2.2.1 y⟩,?_⟩
  have raw : (relax retired.price (rows retired.site) retired.state).bank.raw =
      RawRetirement.relax s.bank.raw retired.price (rows retired.site) := by
    rw [relax_bank]
    change RawRetirement.relax retired.state.raw.get _ _ = RawRetirement.relax s.raw.get _ _
    rw [facts.2.2.2.1]
  have done : (relax retired.price (rows retired.site) retired.state).bank.done =
      RawRetirement.mark s.bank.done retired.site retired.price := by
    funext y
    change (relax retired.price (rows retired.site) retired.state).done.get y =
      RawRetirement.mark s.done.get retired.site retired.price y
    rw [relax_done,facts.2.2.2.2.1,get_put,RawRetirement.mark]
  exact congrArg₂ RawRetirement.Bank.mk raw done

/-- Induct along the actual heap's tie-independent sequence of minimum
choices, keeping the executable priority queue outside the path predicate. -/
theorem run_preserves (rows : Fin n → List (Fin n × ℝ≥0)) (fuel : Nat)
    (P : RawRetirement.Bank (Fin n) ℝ≥0 → Prop)
    (next : ∀ (s : State n ℝ≥0) x p, P s.bank →
      MinimumSpec s.pending (List.finRange n) (some (x,p)) → P (RawRetirement.retire s.bank rows x p))
    {s : State n ℝ≥0} (good : Good s) (initial : P s.bank) : P (run rows fuel s).bank := by
  induction fuel generalizing s with
  | zero => exact initial
  | succ fuel ih =>
    cases got : step rows s with
    | none => simpa only [run,got] using initial
    | some hit =>
      obtain ⟨least,bank⟩ := step_spec good got
      have holds : P hit.state.bank := bank.symm ▸ next s hit.site hit.price initial least
      simpa only [run,got] using ih (step_done good got).1 holds

theorem seeded_bank (seed : Fin n → Option ℝ≥0) : (seeded seed).bank = ⟨seed,fun _ => none⟩ :=
  congrArg₂ RawRetirement.Bank.mk (seeded_spec seed).2.1 (seeded_spec seed).2.2

end Real

end UndirectedSSSP.HandledBodyDijkstra
