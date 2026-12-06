import NativePendingPriority

/-! A newly opened callback starts with a shared empty tournament and installs
only live handles from its retained frontier. Internal writes and retirements
are journalled by the same loop that updates their priority. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFrontier
open scoped NNReal
open IndexedPassiveRetirement (Addressing Storage Cursor TicketOrder Tournament Candidate Fits)
open NativePendingPriority (Retirements runTracked)

variable {T : Type} [DecidableEq T]
def blank : Nat → Tournament T ℝ≥0
  | 0 => .leaf none
  | h+1 =>
    let child := blank h
    IndexedPassiveRetirement.join (2^h) child child

omit [DecidableEq T] in
private theorem empty_fits (h : Nat) : Fits (fun _ => (none : Candidate T ℝ≥0)) h (blank h) := by
  induction h with
  | zero => exact .leaf
  | succ h ih => exact .branch ih ih

omit [DecidableEq T] in
private theorem canonical {f : Nat → Candidate T ℝ≥0} {h : Nat} {a b : Tournament T ℝ≥0}
    (ha : Fits f h a) (hb : Fits f h b) : a=b := by
  induction ha generalizing b with
  | leaf => cases hb; rfl
  | branch _ _ il ir =>
    cases hb with
    | branch left right => rw [il left,ir right]

variable (addr : Addressing T n) (order : TicketOrder T) (admit : T → ℝ≥0 → Prop) [∀t z,Decidable (admit t z)]

def init (store : Storage n ℝ≥0) (touched : List T) : Cursor T ℝ≥0 n :=
  ⟨store,order.refreshMany (RawRetirement.eligible (store.view addr) admit) touched (blank order.height)⟩

def Frontier (store : Storage n ℝ≥0) (changed : List T) : Prop :=
  ∀t∈order.entries.toList,(store.view addr).done t=none → ∀z,(store.view addr).raw t=some z → t∈changed

def ReadyFrontier (store : Storage n ℝ≥0) (changed : List T) : Prop :=
  ∀t∈order.entries.toList,∀z,RawRetirement.eligible (store.view addr) admit t=some z → t∈changed

omit [DecidableEq T] in
theorem ready_of_finite (store : Storage n ℝ≥0) (xs : List T) (h : Frontier addr order store xs) :
    ReadyFrontier addr order admit store xs := by
  intro t listed z value
  obtain ⟨unsettled,price,_⟩ := RawRetirement.eligible_some.mp value
  exact h t listed unsettled z price

theorem init_eq_ready (store : Storage n ℝ≥0) (touched : List T) (found : ReadyFrontier addr order admit store touched) :
    init addr order admit store touched=Cursor.init addr order admit store := by
  let price := RawRetirement.eligible (store.view addr) admit
  let old := fun t => if t∈order.entries.toList then none else price t
  have start : Fits (order.query old) order.height (blank order.height) := by
    apply (empty_fits order.height).congr
    intro i _
    unfold TicketOrder.query
    cases read : order.entries[i]? with
    | none => rfl
    | some t =>
      have inside := List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using read :
        order.entries.toList[i]?=some t)
      simp only [Option.bind_some,old,ite_eq_left inside,Option.map_none]
  have valid : Fits (order.query price) order.height (order.refreshMany price touched (blank order.height)) := by
    apply order.refreshMany_fits touched start
    intro t absent
    by_cases listed : t∈order.entries.toList
    · rw [show old t=none by simp only [old,ite_eq_left listed]]
      cases key : price t with
      | none => rfl
      | some z =>
        exact (absent (found t listed z key)).elim
    · simp only [old,ite_eq_right listed]
  exact congrArg (fun tree => (⟨store,tree⟩ : Cursor T ℝ≥0 n))
    (canonical valid (order.init_fits price))

theorem init_eq (store : Storage n ℝ≥0) (touched : List T) (found : Frontier addr order store touched) :
    init addr order admit store touched=Cursor.init addr order admit store :=
  init_eq_ready addr order admit store touched (ready_of_finite addr order admit store touched found)

def run (rows : T → List (T × ℝ≥0)) (store : Storage n ℝ≥0) (changed : List T) :=
  runTracked addr order admit rows order.entries.size ⟨init addr order admit store changed,changed⟩

theorem actual_ready (rows : T → List (T × ℝ≥0)) (store : Storage n ℝ≥0) (changed : List T)
    (found : ReadyFrontier addr order admit store changed) :
    let out := run addr order admit rows store changed
    out.cursor = Cursor.run addr order admit rows order.entries.size (Cursor.init addr order admit store) ∧
    ∀t,t∉out.touched → t∉changed ∧ (out.cursor.store.view addr).raw t=(store.view addr).raw t ∧
      (out.cursor.store.view addr).done t=(store.view addr).done t := by
  refine ⟨?_,NativePendingPriority.runTracked_untouched addr order admit rows order.entries.size _⟩
  unfold run
  rw [NativePendingPriority.runTracked_exact,init_eq_ready addr order admit store changed found]

theorem actual (rows : T → List (T × ℝ≥0)) (store : Storage n ℝ≥0) (changed : List T)
    (found : Frontier addr order store changed) :
    let out := run addr order admit rows store changed
    out.cursor = Cursor.run addr order admit rows order.entries.size (Cursor.init addr order admit store) ∧
    ∀t,t∉out.touched → t∉changed ∧ (out.cursor.store.view addr).raw t=(store.view addr).raw t ∧
      (out.cursor.store.view addr).done t=(store.view addr).done t :=
  actual_ready addr order admit rows store changed (ready_of_finite addr order admit store changed found)

end UndirectedSSSP.NativeSoftBodyFrontier
