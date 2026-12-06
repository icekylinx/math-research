import NativeSparseForestCost
import HandledBodyDijkstra

/-! During a single Section 9 closure the ready heap is ordered by physical
price. Each original-edge relaxation changes the raw bank and immediately tests
its true-LCA gate before the next extraction. Non-ready offers stay in the
physical bank for a later observation. -/

noncomputable section
namespace UndirectedSSSP.NativeReadyOffers

open scoped NNReal
open RawRetirement (Bank)
open HandledHeap (Site)

abbrev Gate (n : Nat) := Site n → ℝ≥0 → Bool

def Down (accept : Gate n) := ∀ x a b, a≤b → accept x b=true → accept x a=true

structure State (n : Nat) where
  raw : Vector (Option ℝ≥0) n
  ready : HandledBodyDijkstra.State n ℝ≥0

def State.bank (s : State n) : Bank (Site n) ℝ≥0 := ⟨s.raw.get,s.ready.done.get⟩

structure Good (accept : Gate n) (s : State n) : Prop where
  heap : HandledBodyDijkstra.Good s.ready
  visible : ∀ x, s.ready.done.get x=none → s.ready.raw.get x=(s.raw.get x).filter (accept x)

/-- One addressed physical write. Only the gate passing branch touches the
priority queue. The heap's genuine decrease cost is included in the meter. -/
def offer (accept : Gate n) (s : State n) (x : Site n) (z : ℝ≥0) : State n × Nat :=
  let raw := s.raw.set x (RawRetirement.improved (s.raw.get x) z)
  if accept x z then
    let next := HandledBodyDijkstra.offer s.ready x z
    (⟨raw,next.1⟩,2+next.2)
  else (⟨raw,s.ready⟩,2)

private theorem raw_set (s : State n) (x y : Site n) (z : ℝ≥0) :
    (s.raw.set x (RawRetirement.improved (s.raw.get x) z)).get y=RawRetirement.write s.bank.raw x z y := by
  by_cases same : y=x
  · subst y; rw [RawRetirement.write,ite_eq_left rfl]; exact Vector.getElem_set_self x.isLt
  · rw [RawRetirement.write,ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt (fun h => same (Fin.ext h.symm))

private theorem filtered {pred : ℝ≥0 → Bool} (down : ∀ a b, a≤b → pred b=true → pred a=true)
    (old : Option ℝ≥0) (z : ℝ≥0) :
    (RawRetirement.improved old z).filter pred = if pred z then RawRetirement.improved (old.filter pred) z else old.filter pred := by
  cases old with
  | none => cases h : pred z <;> simp [RawRetirement.improved,Option.filter,h]
  | some w =>
    by_cases earlier : w≤z
    · cases h : pred z with
      | false => simp [RawRetirement.improved,earlier]
      | true => simp [RawRetirement.improved,Option.filter,earlier,down w z earlier h]
    · have smaller := le_of_lt (lt_of_not_ge earlier)
      cases h : pred w with
      | true => simp [RawRetirement.improved,Option.filter,earlier,h,down z w smaller h]
      | false => cases p : pred z <;> simp [RawRetirement.improved,Option.filter,earlier,h,p]

theorem offer_bank (accept : Gate n) (s : State n) (x : Site n) (z : ℝ≥0) :
    (offer accept s x z).1.bank = ⟨RawRetirement.write s.bank.raw x z,s.bank.done⟩ := by
  unfold offer
  split <;> exact congrArg₂ Bank.mk (funext (fun y => raw_set s x y z)) (by simp [State.bank])

theorem offer_good (accept : Gate n) (down : Down accept) {s : State n} (good : Good accept s) (x : Site n) (z : ℝ≥0) :
    Good accept (offer accept s x z).1 := by
  have after := HandledBodyDijkstra.offer_good good.heap x z
  have price := HandledBodyDijkstra.offer_bank s.ready x z
  have bits := HandledBodyDijkstra.offer_done s.ready x z
  have rule := filtered (down x) (s.raw.get x) z
  cases pass : accept x z with
  | false =>
    simp only [offer,pass,Bool.false_eq_true,↓reduceIte]
    refine ⟨good.heap,?_⟩
    intro y live
    change s.ready.raw.get y=((s.raw.set x (RawRetirement.improved (s.raw.get x) z)).get y).filter (accept y)
    rw [raw_set]
    by_cases same : y=x
    · subst y; simpa [RawRetirement.write,State.bank,rule,pass] using good.visible x live
    · simpa [RawRetirement.write,same,State.bank] using good.visible y live
  | true =>
    simp only [offer,pass,↓reduceIte]
    refine ⟨after,?_⟩
    intro y live
    rw [bits] at live
    change (HandledBodyDijkstra.offer s.ready x z).1.bank.raw y=((s.raw.set x (RawRetirement.improved (s.raw.get x) z)).get y).filter (accept y)
    rw [price,raw_set]
    by_cases same : y=x
    · subst y; simp [RawRetirement.write,State.bank,HandledBodyDijkstra.State.bank,good.visible x live,rule,pass]
    · simpa [RawRetirement.write,same,State.bank,HandledBodyDijkstra.State.bank] using good.visible y live

theorem offer_cost (accept : Gate n) {s : State n} (good : Good accept s) (x : Site n) (z : ℝ≥0) :
    (offer accept s x z).2+HandledHeap.potential (offer accept s x z).1.ready.queue.forest ≤
      HandledHeap.potential s.ready.queue.forest+6 := by
  have paid := HandledBodyDijkstra.offer_credit good.heap x z
  cases pass : accept x z <;> simp only [offer,pass,Bool.false_eq_true,↓reduceIte] <;> omega

/-- Use the graph row's real sender price and edge weights in list order. -/
def relax (accept : Gate n) (p : ℝ≥0) : List (Site n × ℝ≥0) → State n → State n × Nat
  | [],s => (s,0)
  | (x,w)::row,s =>
    let update := offer accept s x (p+w)
    let rest := relax accept p row update.1
    (rest.1,update.2+rest.2)

theorem relaxed (accept : Gate n) (down : Down accept) (p : ℝ≥0) (row : List (Site n × ℝ≥0))
    (s : State n) (good : Good accept s) :
    let out := relax accept p row s
    Good accept out.1 ∧ out.1.bank=⟨RawRetirement.relax s.bank.raw p row,s.bank.done⟩ ∧
      out.2+HandledHeap.potential out.1.ready.queue.forest≤HandledHeap.potential s.ready.queue.forest+6*row.length := by
  induction row generalizing s with
  | nil => exact ⟨good,rfl,by simp [relax]⟩
  | cons pair row ih =>
    obtain ⟨x,w⟩ := pair
    let now := offer accept s x (p+w)
    let next := relax accept p row now.1
    have head : now.1.bank=⟨RawRetirement.write s.bank.raw x (p+w),s.bank.done⟩ := offer_bank ..
    obtain ⟨ok,eq,tail⟩ := ih now.1 (offer_good accept down good x (p+w))
    refine ⟨ok,by change next.1.bank=_; rw [show next.1.bank=_ from eq,head]; rfl,?_⟩
    have cost := offer_cost accept good x (p+w)
    change now.2+HandledHeap.potential now.1.ready.queue.forest≤_ at cost
    change next.2+HandledHeap.potential next.1.ready.queue.forest≤_ at tail
    change now.2+next.2+HandledHeap.potential next.1.ready.queue.forest≤_+6*(row.length+1)
    omega

/-- Exact visibility in the handled queue selects a physical minimum at every
return from the original outgoing row, including any newly admitted offer. -/
theorem pending (accept : Gate n) {s : State n} (good : Good accept s) (x : Site n) :
    s.ready.pending x=RawRetirement.eligible s.bank (fun i p => accept i p=true) x := by
  cases done_ : s.ready.done.get x with
  | none => simp [HandledBodyDijkstra.State.pending,RawRetirement.eligible,State.bank,done_,good.visible x done_];
            cases h : s.raw.get x <;> simp [Option.filter]
  | some => simp [HandledBodyDijkstra.State.pending,RawRetirement.eligible,State.bank,done_]

theorem minimum (accept : Gate n) {s : State n} (good : Good accept s) :
    RawRetirement.MinimumSpec (RawRetirement.eligible s.bank (fun i p => accept i p=true)) (List.finRange n)
      ((HandledBodyDijkstra.pop s.ready).map (fun hit => (hit.site,hit.price))) := by
  cases result : HandledBodyDijkstra.pop s.ready with
  | none =>
    intro x _; rw [←pending accept good]; exact HandledBodyDijkstra.pop_none good.heap result x
  | some hit =>
    obtain ⟨_,selected,least,_⟩ := HandledBodyDijkstra.pop_properties good.heap result
    exact ⟨List.mem_finRange _,(pending accept good _).symm.trans selected,fun x _ w ready => least x w ((pending accept good x).trans ready)⟩

end UndirectedSSSP.NativeReadyOffers
