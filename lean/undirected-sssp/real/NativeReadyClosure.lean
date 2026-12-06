import NativeReadyOffers

/-! Physical closure at a fixed native callback. The ready heap always exposes
a true minimum among all currently admitted physical prices. Each successful
pop discharges one original outgoing row, whose writes are visible before the
next pop. The row scan and the real heap reconstruction are both metered. -/

noncomputable section
namespace UndirectedSSSP.NativeReadyClosure

open scoped NNReal
open HandledHeap (Site)
open NativeReadyOffers (State Gate Down Good)
open HeapDegreeHistory (bucketCapacity)
open RawRetirement (Bank)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

/-- Use the entry bank's actual retired flags. Every finite admitted live price
is installed once when starting from a physical snapshot. -/
def load (accept : Gate n) (raw done_ : Vector (Option ℝ≥0) n) : State n :=
  let ready := HandledBodyDijkstra.seeded fun x => if done_.get x=none then (raw.get x).filter (accept x) else none
  ⟨raw,{ready with done := done_}⟩

theorem loaded (accept : Gate n) (raw done_ : Vector (Option ℝ≥0) n) :
    Good accept (load accept raw done_) ∧ (load accept raw done_).bank=⟨raw.get,done_.get⟩ := by
  let seed := fun x => if done_.get x=none then (raw.get x).filter (accept x) else none
  let ready := HandledBodyDijkstra.seeded seed
  obtain ⟨base,price,closed⟩ := HandledBodyDijkstra.seeded_spec seed
  have fields (x : Site n) := (congrFun price x)
  refine ⟨⟨⟨base.heap,base.history,?_⟩,?_⟩,rfl⟩
  · intro x
    change ready.queue.key.get x=(if done_.get x=none then ready.raw.get x else none)
    have eq := base.keys x
    change ready.queue.key.get x=(if ready.done.get x=none then ready.raw.get x else none) at eq
    rw [show ready.done.get x=none from congrFun closed x,ite_eq_left rfl,show ready.raw.get x=seed x from fields x] at eq
    rw [eq,show ready.raw.get x=seed x from fields x]
    by_cases h : done_.get x=none <;> simp [seed,h]
  · intro x live
    change ready.raw.get x=(raw.get x).filter (accept x)
    rw [show ready.raw.get x=seed x from fields x]
    exact ite_eq_left live

structure Step (n : Nat) where
  ticket : Site n
  price : ℝ≥0
  state : State n
  work : Nat
  writes : Nat

/-- The row list is consumed only after a real cached minimum is extracted. -/
def step (accept : Gate n) (rows : Site n → List (Site n × ℝ≥0)) (s : State n) : Option (Step n) := do
  let hit ← HandledBodyDijkstra.pop s.ready
  let paid := NativeReadyOffers.relax accept hit.price (rows hit.site) ⟨s.raw,hit.state⟩
  return ⟨hit.site,hit.price,paid.1,1+HeapDeleteCost.actualDeleteWork s.ready.queue hit.site (bucketCapacity n)+paid.2,
    (rows hit.site).length⟩

def credit (s : State n) := HeapDeleteCost.workPotential s.ready.queue.forest

private theorem finished_get {s : State n} {hit : HandledBodyDijkstra.Popped n ℝ≥0} (heap : HandledBodyDijkstra.Good s.ready)
    (popped : HandledBodyDijkstra.pop s.ready=some hit) (y : Site n) :
    hit.state.done.get y=RawRetirement.mark s.bank.done hit.site hit.price y := by
  have fields := (HandledBodyDijkstra.pop_properties heap popped).2.2.2.2.1
  rw [fields]
  change (s.ready.done.set hit.site (some hit.price)).get y=_
  by_cases same : y=hit.site
  · subst y; rw [RawRetirement.mark,ite_eq_left rfl]; exact Vector.getElem_set_self hit.site.isLt
  · rw [RawRetirement.mark,ite_eq_right same]
    exact Vector.getElem_set_ne hit.site.isLt y.isLt (fun h => same (Fin.ext h.symm))

private theorem after_pop (accept : Gate n) {s : State n} (good : Good accept s)
    {hit : HandledBodyDijkstra.Popped n ℝ≥0} (popped : HandledBodyDijkstra.pop s.ready=some hit) :
    Good accept (⟨s.raw,hit.state⟩ : State n) := by
  have facts := HandledBodyDijkstra.pop_properties good.heap popped
  refine ⟨facts.1,?_⟩
  intro y open_
  change hit.state.done.get y=none at open_
  rw [finished_get good.heap popped y] at open_
  by_cases same : y=hit.site
  · simp [same,RawRetirement.mark] at open_
  · have before : s.ready.done.get y=none := by simpa [RawRetirement.mark,same,State.bank] using open_
    change hit.state.raw.get y=(s.raw.get y).filter (accept y)
    rw [facts.2.2.2.1]
    exact good.visible y before

/-- Successful extraction both realizes the mathematical physical minimum and
performs precisely the original raw-bank retirement at that chosen ticket. -/
theorem step_exact (accept : Gate n) (down : Down accept) (rows : Site n → List (Site n × ℝ≥0))
    {s : State n} (good : Good accept s) {out : Step n} (issued : step accept rows s=some out) :
    Good accept out.state ∧
      RawRetirement.MinimumSpec (RawRetirement.eligible s.bank (fun x z => accept x z=true)) (List.finRange n)
        (some (out.ticket,out.price)) ∧ out.state.bank=RawRetirement.retire s.bank rows out.ticket out.price ∧
      out.writes=(rows out.ticket).length ∧ out.work+credit out.state≤credit s+16*bucketCapacity n+4+42*out.writes := by
  cases popped : HandledBodyDijkstra.pop s.ready with
  | none => simp [step,popped] at issued
  | some hit =>
    let mid : State n := ⟨s.raw,hit.state⟩
    let next := NativeReadyOffers.relax accept hit.price (rows hit.site) mid
    have actual : (⟨hit.site,hit.price,next.1,1+HeapDeleteCost.actualDeleteWork s.ready.queue hit.site (bucketCapacity n)+next.2,
        (rows hit.site).length⟩ : Step n)=out := Option.some.inj (by simpa [step,popped,mid,next] using issued)
    subst out
    have entered : Good accept mid := after_pop accept good popped
    obtain ⟨valid,equal,charged⟩ := NativeReadyOffers.relaxed accept down hit.price (rows hit.site) mid entered
    have min_ := NativeReadyOffers.minimum accept good
    rw [popped] at min_
    have after : mid.bank=⟨s.bank.raw,RawRetirement.mark s.bank.done hit.site hit.price⟩ :=
      congrArg₂ Bank.mk rfl (funext (finished_get good.heap popped))
    refine ⟨valid,min_,?_,rfl,?_⟩
    · change next.1.bank=_
      rw [show next.1.bank=_ from equal,after]
      rfl
    · have facts := HandledBodyDijkstra.pop_properties good.heap popped
      have ext : (HandledHeap.liveSet s.ready.queue.forest).card≤n := by simpa using Finset.card_le_univ (HandledHeap.liveSet s.ready.queue.forest)
      have popCost := HeapDeleteCost.actualDeleteWork_amortized (good.heap.heap.ready hit.site facts.2.2.2.2.2.1)
        good.heap.history (bucketCapacity n) ext (le_refl _)
      rw [←facts.2.2.2.2.2.2] at popCost
      change next.2+HandledHeap.potential next.1.ready.queue.forest≤HandledHeap.potential mid.ready.queue.forest+6*(rows hit.site).length at charged
      have paid := HeapDeleteCost.scale_credit charged
      change next.2+credit next.1≤credit mid+7*(6*(rows hit.site).length) at paid
      change HeapDeleteCost.actualDeleteWork s.ready.queue hit.site (bucketCapacity n)+credit mid≤credit s+16*bucketCapacity n+3 at popCost
      change 1+HeapDeleteCost.actualDeleteWork s.ready.queue hit.site (bucketCapacity n)+next.2+credit next.1≤credit s+16*bucketCapacity n+4+42*(rows hit.site).length
      omega

end UndirectedSSSP.NativeReadyClosure
