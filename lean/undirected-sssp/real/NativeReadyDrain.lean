import NativeReadyClosure

/-! Drain an entire ready closure, including its newly generated original-edge
writes. Each site pays for at most one physical extraction. Every due protected
receipt is retired at its true physical price, for every minimum tie choice. -/

noncomputable section
namespace UndirectedSSSP.NativeReadyDrain

open scoped NNReal
open HandledHeap (Site)
open NativeReadyOffers (State Gate Down Good)
open NativeReadyClosure (Step step credit)
open HeapDegreeHistory (bucketCapacity)

structure Result (n : Nat) where
  state : State n
  work : Nat
  pops : Nat
  writes : Nat

def run (gate : Gate n) (rows : Site n → List (Site n × ℝ≥0)) : Nat → State n → Result n
  | 0,s => ⟨s,1,0,0⟩
  | fuel+1,s =>
    match step gate rows s with
    | none => ⟨s,1,0,0⟩
    | some hit =>
      let later := run gate rows fuel hit.state
      ⟨later.state,hit.work+later.work,1+later.pops,hit.writes+later.writes⟩

def live (s : State n) := Finset.univ.filter (fun x : Site n => s.bank.done x=none)

def edges (rows : Site n → List (Site n × ℝ≥0)) (s : State n) := ∑ x ∈ live s, (rows x).length

def eligible (gate : Gate n) (s : State n) := RawRetirement.eligible s.bank (fun x z => gate x z=true)

private theorem removed (gate : Gate n) (down : Down gate) (rows : Site n → List (Site n × ℝ≥0))
    {s : State n} (good : Good gate s) {hit : Step n} (fired : step gate rows s=some hit) :
    live hit.state=(live s).erase hit.ticket ∧ hit.ticket∈live s := by
  have actual := NativeReadyClosure.step_exact gate down rows good fired
  have before := (RawRetirement.eligible_some.mp actual.2.1.2.1).1
  refine ⟨?_,by simp [live,before]⟩
  ext x
  simp only [live,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,actual.2.2.1,RawRetirement.retire,RawRetirement.mark]
  by_cases same : x=hit.ticket <;> simp [same]

private theorem missed (gate : Gate n) (rows : Site n → List (Site n × ℝ≥0)) {s : State n}
    (good : Good gate s) (empty : step gate rows s=none) (x : Site n) : eligible gate s x=none := by
  cases fired : HandledBodyDijkstra.pop s.ready with
  | none => exact (NativeReadyOffers.pending gate good x).symm.trans (HandledBodyDijkstra.pop_none good.heap fired x)
  | some hit => simp [step,fired] at empty

/-- Exact conservation of all pop and row charges along the physical sequence. -/
theorem account (gate : Gate n) (down : Down gate) (rows : Site n → List (Site n × ℝ≥0))
    (fuel : Nat) {s : State n} (good : Good gate s) :
    let o := run gate rows fuel s
    Good gate o.state ∧ o.pops+(live o.state).card=(live s).card ∧ o.writes+edges rows o.state=edges rows s ∧
      o.work+credit o.state≤credit s+(16*bucketCapacity n+4)*o.pops+42*o.writes+1 := by
  induction fuel generalizing s with
  | zero => exact ⟨good,by simp [run],by simp [run],by simp [run,Nat.add_comm]⟩
  | succ k ih =>
    cases fired : step gate rows s with
    | none => exact ⟨by simpa [run,fired] using good,by simp [run,fired],by simp [run,fired],by simp [run,fired,Nat.add_comm]⟩
    | some hit =>
      let next := run gate rows k hit.state
      obtain ⟨ok,_,_,visits,paid⟩ := NativeReadyClosure.step_exact gate down rows good fired
      obtain ⟨rest,pops,writes,bill⟩ := ih ok
      obtain ⟨gone,mem⟩ := removed gate down rows good fired
      have count := Finset.card_erase_of_mem mem
      have kept : 0<(live s).card := Finset.card_pos.mpr ⟨_,mem⟩
      have mass := Finset.sum_erase_add (s := live s) (fun x => (rows x).length) mem
      rw [←gone] at count mass
      change edges rows hit.state+(rows hit.ticket).length=edges rows s at mass
      change next.pops+(live next.state).card=(live hit.state).card at pops
      change next.writes+edges rows next.state=edges rows hit.state at writes
      change next.work+credit next.state≤credit hit.state+(16*bucketCapacity n+4)*next.pops+42*next.writes+1 at bill
      rw [run,fired]
      refine ⟨rest,by change 1+next.pops+(live next.state).card=_; omega,by change hit.writes+next.writes+edges rows next.state=_; omega,?_⟩
      change hit.work+next.work+credit next.state≤credit s+(16*bucketCapacity n+4)*(1+next.pops)+42*(hit.writes+next.writes)+1
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]
      omega

theorem drained (gate : Gate n) (down : Down gate) (rows : Site n → List (Site n × ℝ≥0))
    (fuel : Nat) {s : State n} (good : Good gate s) (enough : (live s).card≤fuel) :
    ∀ x, eligible gate (run gate rows fuel s).state x=none := by
  induction fuel generalizing s with
  | zero =>
    intro x
    have empty : live s=∅ := Finset.card_eq_zero.mp (by omega)
    have done_ : s.bank.done x≠none := by
      intro h
      have mem : x∈live s := by simp [live,h]
      rw [empty] at mem
      exact Finset.notMem_empty x mem
    change RawRetirement.eligible s.bank _ x=none
    cases h : s.bank.done x with
    | none => exact (done_ h).elim
    | some => simp [RawRetirement.eligible,h]
  | succ k ih =>
    cases fired : step gate rows s with
    | none => simpa [run,fired] using missed gate rows good fired
    | some hit =>
      obtain ⟨gone,mem⟩ := removed gate down rows good fired
      have size := Finset.card_erase_of_mem mem
      rw [←gone] at size
      have ok := (NativeReadyClosure.step_exact gate down rows good fired).1
      simpa [run,fired] using ih ok (by omega)

/-- Any true minimum may be put first in the proof roster. Thus the existing
protected-path argument applies to the heap's actual tie choice. -/
private theorem choose {f : Site n → Option ℝ≥0} {v : Site n} {z : ℝ≥0}
    (least : RawRetirement.MinimumSpec f (List.finRange n) (some (v,z))) :
    RawRetirement.minimum f (v::List.finRange n)=some (v,z) := by
  rw [RawRetirement.minimum,least.2.1]
  have facts := RawRetirement.minimum_spec f (List.finRange n)
  cases found : RawRetirement.minimum f (List.finRange n) with
  | none => rfl
  | some p =>
    obtain ⟨x,k⟩ := p
    rw [found] at facts
    simp [least.2.2 x facts.1 k facts.2.1]

/-- Protected-path correctness uses the outgoing rows actually relaxed by
this heap. No preferred order of equal physical prices is assumed. -/
theorem protected_closure (gate : Gate n) (down : Down gate) (rows : Site n → List (Site n × ℝ≥0))
    (seed : Site n → Prop) (leg : Site n → ℝ≥0 → Site n → Prop) (truth : Site n → ℝ≥0)
    (includes : ∀ {x w y}, leg x w y → (y,w)∈rows x)
    (bellman : ∀ x y w, (y,w)∈rows x → truth y≤truth x+w)
    {s : State n} (good : Good gate s) (start : RawRetirement.ReadyState s.bank seed leg truth (fun x z => gate x z=true)) :
    let out := (run gate rows n s).state
    (∀ {x z}, RawRetirement.Protected seed leg x → out.bank.done x=some z → z=truth x) ∧
      ∀ {x}, RawRetirement.Protected seed leg x → gate x (truth x)=true → out.bank.done x=some (truth x) := by
  have maintains (fuel : Nat) (s : State n) (valid : Good gate s)
      (known : RawRetirement.ReadyState s.bank seed leg truth (fun x z => gate x z=true)) :
      RawRetirement.ReadyState (run gate rows fuel s).state.bank seed leg truth (fun x z => gate x z=true) := by
    induction fuel generalizing s with
    | zero => exact known
    | succ k ih =>
      cases fired : step gate rows s with
      | none => simpa [run,fired] using known
      | some hit =>
        have actual := NativeReadyClosure.step_exact gate down rows valid fired
        have after := RawRetirement.retire_preserves le_antisymm known (hit.ticket::List.finRange n)
          (fun x _ => List.mem_cons_of_mem _ (List.mem_finRange x)) rows includes bellman (choose actual.2.1)
        rw [←actual.2.2.1] at after
        simpa [run,fired] using ih hit.state actual.1 after
  let out := (run gate rows n s).state
  have final := maintains n s good start
  have rowsEmpty := drained gate down rows n good (show (live s).card≤n by simpa using Finset.card_le_univ (live s))
  have stop : RawRetirement.minimum (eligible gate out) (List.finRange n)=none := by
    have facts := RawRetirement.minimum_spec (eligible gate out) (List.finRange n)
    cases selected : RawRetirement.minimum (eligible gate out) (List.finRange n) with
    | none => rfl
    | some pair => rw [selected] at facts; have conflict := facts.2.1; rw [rowsEmpty pair.1] at conflict; contradiction
  exact ⟨fun p h => final.previous p h,fun p due => RawRetirement.deadline_when_drained le_antisymm final (List.finRange n)
    (fun x _ => List.mem_finRange x) stop p due⟩

end UndirectedSSSP.NativeReadyDrain
