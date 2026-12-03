import SSSP.Addresses

/-! Least common addresses on a topologically ordered list of incidences. -/

namespace UndirectedSSSP.AddressRelaxation

open Addresses (Row)
variable {V E : Type} [DecidableEq V]

/-- Scan a finite head fiber in ascending order. -/
def first (test : Nat → Bool) (start : Nat) : Nat → Option Nat
  | 0 => none
  | count + 1 => if test start then some start else first test (start + 1) count

theorem first_sound {p : Nat → Bool} {lo count x : Nat} (found : first p lo count = some x) :
    lo ≤ x ∧ x < lo + count ∧ p x = true := by
  induction count generalizing lo with
  | zero => simp [first] at found
  | succ count ih =>
    cases yes : p lo with
    | false =>
      have result := ih (lo := lo+1) (by simpa [first,yes] using found)
      exact ⟨by omega,by omega,result.2.2⟩
    | true =>
      have eq : lo = x := by simpa [first,yes] using found
      subst x
      exact ⟨Nat.le_refl _,by omega,yes⟩

theorem first_le {p : Nat → Bool} {lo count y : Nat}
    (lower : lo ≤ y) (upper : y < lo + count) (valid : p y = true) :
    ∃ x ≤ y, first p lo count = some x := by
  induction count generalizing lo with
  | zero => omega
  | succ count ih =>
    cases yes : p lo with
    | true => exact ⟨lo,lower,by simp [first,yes]⟩
    | false =>
      have different : lo ≠ y := fun equal => by simp [equal,valid] at yes
      obtain ⟨x,least,hx⟩ := ih (lo := lo+1) (by omega) (by omega)
      exact ⟨x,least,by simpa [first,yes] using hx⟩

/-- Each incidence can raise only its head. A later incidence must leave
the tail of every earlier one fixed. Parallel and converging rows are allowed. -/
def Ordered (row : E → Row V) (edges : List E) : Prop :=
  edges.Pairwise (fun e f => (row e).tail ≠ (row f).head) ∧
    ∀ e ∈ edges, (row e).tail ≠ (row e).head

def Feasible (row : E → Row V) (cap : V → Nat) (edges : List E) (x : V → Nat) : Prop :=
  (∀ v, x v ≤ cap v) ∧ ∀ e ∈ edges, (row e).permits (x (row e).tail) (x (row e).head)

def write (x : V → Nat) (v : V) (i : Nat) := fun u => if u = v then i else x u

def sweep (row : E → Row V) (test : E → Nat → Nat → Bool) (cap : V → Nat) :
    List E → (V → Nat) → Option (V → Nat)
  | [], x => some x
  | e :: rest, x =>
    let t := (row e).tail
    let h := (row e).head
    match first (test e (x t)) (x h) (cap h + 1 - x h) with
    | none => none
    | some i => sweep row test cap rest (write x h i)

variable {row : E → Row V} {test : E → Nat → Nat → Bool} {cap : V → Nat}

private theorem stable {es : List E} {x z : V → Nat}
    (ran : sweep row test cap es x = some z) (v : V) (unused : ∀ e ∈ es, v ≠ (row e).head) :
    z v = x v := by
  induction es generalizing x with
  | nil => cases Option.some.inj ran; rfl
  | cons e rest ih =>
    unfold sweep at ran
    dsimp only at ran
    split at ran
    · contradiction
    · rw [ih ran (fun f hf => unused f (List.mem_cons_of_mem _ hf))]
      simp [write,unused e List.mem_cons_self]

theorem sweep_sound (exactTest : ∀ e i j, test e i j = true ↔ (row e).permits i j)
    {es : List E} (order : Ordered row es) {x z : V → Nat} (bounded : ∀ v, x v ≤ cap v)
    (ran : sweep row test cap es x = some z) :
    (∀ v, x v ≤ z v) ∧ Feasible row cap es z := by
  induction es generalizing x with
  | nil =>
    cases Option.some.inj ran
    exact ⟨fun _ => Nat.le_refl _,bounded,by simp⟩
  | cons e rest ih =>
    obtain ⟨later,sorted⟩ := List.pairwise_cons.mp order.1
    have loop := order.2 e List.mem_cons_self
    have tailOrder : Ordered row rest := ⟨sorted,fun f hf => order.2 f (List.mem_cons_of_mem _ hf)⟩
    unfold sweep at ran
    dsimp only at ran
    split at ran
    · contradiction
    next i found =>
      let t := (row e).tail
      let h := (row e).head
      have r := first_sound found
      have hi : i ≤ cap h := by have := bounded h; dsimp only [h] at *; omega
      have increase v : x v ≤ write x h i v := by
        by_cases same : v = h
        · simpa [write,same] using r.1
        · simp [write,same]
      have inside v : write x h i v ≤ cap v := by
        by_cases same : v = h
        · simpa [write,same] using hi
        · simpa [write,same] using bounded v
      obtain ⟨grows,capZ,valid⟩ := ih tailOrder inside ran
      refine ⟨fun v => Nat.le_trans (increase v) (grows v),capZ,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | mem
      · have unchanged : z t = x t := (stable ran t later).trans (ite_eq_right loop)
        have head : i ≤ z h := by simpa [write] using grows h
        exact unchanged ▸ (row f).later head ((exactTest _ _ _).mp r.2.2)
      · exact valid f mem

/-- Every feasible dominating assignment survives the scan. This direction
does not require that the input is ordered. -/
theorem sweep_least (exactTest : ∀ e i j, test e i j = true ↔ (row e).permits i j)
    {es : List E} {x y : V → Nat} (below : ∀ v, x v ≤ y v) (valid : Feasible row cap es y) :
    ∃ z, sweep row test cap es x = some z ∧ ∀ v, z v ≤ y v := by
  induction es generalizing x with
  | nil => exact ⟨x,rfl,below⟩
  | cons e rest ih =>
    let t := (row e).tail
    let h := (row e).head
    have pass := (row e).earlier (below t) (valid.2 e List.mem_cons_self)
    have capH := valid.1 h
    have lo := below h
    obtain ⟨i,small,found⟩ := first_le (lo := x h) (count := cap h+1-x h) lo
      (by omega) ((exactTest _ _ _).mpr pass)
    have next v : write x h i v ≤ y v := by
      by_cases same : v = h
      · simpa [write,same] using small
      · simpa [write,same] using below v
    obtain ⟨z,ran,last⟩ := ih next ⟨valid.1,fun f hf => valid.2 f (List.mem_cons_of_mem _ hf)⟩
    exact ⟨z,by simpa [sweep,t,h,found] using ran,last⟩

/-- From zero, the sweep returns precisely the least feasible assignment.
Failure rules out a simultaneous bounded choice for the supplied rows. -/
theorem sweep_spec (exactTest : ∀ e i j, test e i j = true ↔ (row e).permits i j)
    (es : List E) (order : Ordered row es) :
    match sweep row test cap es (fun _ => 0) with
    | none => ¬ ∃ y, Feasible row cap es y
    | some z => Feasible row cap es z ∧ ∀ y, Feasible row cap es y → ∀ v, z v ≤ y v := by
  cases ran : sweep row test cap es (fun _ => 0) with
  | none =>
    rintro ⟨y,valid⟩
    obtain ⟨_,found,_⟩ := sweep_least exactTest (fun v => Nat.zero_le (y v)) valid
    rw [ran] at found
    contradiction
  | some z =>
    refine ⟨(sweep_sound exactTest order (fun v => Nat.zero_le (cap v)) ran).2,?_⟩
    intro y valid
    obtain ⟨a,found,least⟩ := sweep_least exactTest (fun v => Nat.zero_le (y v)) valid
    exact Option.some.inj (found.symm.trans ran) ▸ least

end UndirectedSSSP.AddressRelaxation
