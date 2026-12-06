import NativeSoftBodyWakeBank
import NativeSoftBodyFastRows

/-! A root-indexed survivor cohort probes a bounded prefix at its actual
deadline. A short cohort stays resident until a true winner is eligible.
Long cohorts that exhaust their allowance return to the changed frontier. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySurvivorReplay
open scoped NNReal
open IndexedPassiveRetirement (TicketOrder Storage Addressing)
open NativeSoftBodyHeapClosure (Empty Good close start price run pop relax)
open NativeSoftBodyWakeBank (Page select take)

def listed (order : TicketOrder T) (t : T) := !(order.positions t).isEmpty

theorem listed_iff (order : TicketOrder T) (t : T) : listed order t=true ↔ t∈order.entries.toList := by
  simp only [listed,Bool.not_eq_true']
  rw [List.isEmpty_eq_false_iff]
  constructor
  · intro nonempty
    cases h : order.positions t with
    | nil => exact (nonempty h).elim
    | cons i tail =>
      have mem : i∈order.positions t := h ▸ List.mem_cons_self
      exact List.mem_iff_getElem?.mpr ⟨i,by simpa using (order.positions_exact t i).mp mem⟩
  · intro mem
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
    have listed := (order.positions_exact t i).mpr (by simpa using slot)
    rintro nil; simp [nil] at listed

structure Probe where
  use : Bool
  tests : Nat

/-- Poll at most the hook's static depth allowance. A longer unresolved
generation falls back to its retained list when the prefix runs out. -/
def probe (ready : X→Bool) : Nat → List X → Probe
  | _,[] => ⟨false,0⟩
  | 0,_::_ => ⟨true,0⟩
  | k+1,x::xs =>
    if ready x then ⟨true,1⟩ else
      let rest := probe ready k xs
      ⟨rest.use,rest.tests+1⟩

theorem probed (ready : X→Bool) (budget : Nat) (xs : List X) :
    (probe ready budget xs).tests≤budget ∧
    ((probe ready budget xs).use=true ↔ budget<xs.length ∨ ∃x∈xs,ready x=true) := by
  induction budget generalizing xs with
  | zero => cases xs <;> simp [probe]
  | succ k ih =>
    cases xs with
    | nil => simp [probe]
    | cons x xs =>
      by_cases due : ready x
      · simp [probe,due]
      · have old := ih xs
        simp only [probe,ite_eq_right due,List.length_cons,Nat.add_lt_add_iff_right,List.mem_cons]
        exact ⟨Nat.succ_le_succ old.1,by rw [old.2];grind⟩

structure Decision (b : Nat) where
  active : Option (Fin b)
  tests : Nat

def check (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) : Decision b :=
  match select p root body with
  | none => ⟨none,0⟩
  | some j =>
    let result := probe ready budget (p.bank.pending.get j)
    ⟨if result.use then some j else none,result.tests⟩

theorem work (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) :
    (check p root body ready budget).tests≤budget := by
  cases choice : select p root body with
  | none => simp [check,choice]
  | some j => simpa only [check,choice] using (probed ready budget (p.bank.pending.get j)).1

theorem present (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) (j : Fin b)
    (atRoot : select p root body=some j) {i : Fin n} (mem : i∈p.bank.pending.get j) (due : ready i=true) :
    (check p root body ready budget).active=some j := by
  have yes := (probed ready budget (p.bank.pending.get j)).2.mpr (.inr ⟨i,mem,due⟩)
  simp [check,atRoot,yes]

theorem released (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (budget : Nat) :
    let xs := (take (check p root body ready budget).active p).1
    xs=[] ∨ budget<xs.length ∨ ∃i∈xs,ready i=true := by
  cases choice : select p root body with
  | none => simp [take,check,choice]
  | some j =>
    by_cases used : (probe ready budget (p.bank.pending.get j)).use
    · exact Or.inr (by simpa only [check,choice,ite_eq_left used,take,NativeSoftBodyPending.take] using
        (probed ready budget (p.bank.pending.get j)).2.mp used)
    · simp [take,check,choice,used]

variable [DecidableEq T] (addr : Addressing T n) (order : TicketOrder T)
variable (admit : T→ℝ≥0→Prop) [∀t z,Decidable (admit t z)]

def ready (store : Storage n ℝ≥0) (i : Fin n) :=
  let t := addr.decode i
  listed order t && (price addr admit store t).isSome

omit [DecidableEq T] in
theorem ready_iff (store : Storage n ℝ≥0) (i : Fin n) :
    ready addr order admit store i=true ↔ addr.decode i∈order.entries.toList ∧ ∃z,price addr admit store (addr.decode i)=some z := by
  simp only [ready,Bool.and_eq_true,listed_iff,Option.isSome_iff_exists]

omit [DecidableEq T] in
private theorem row_pops (p : ℝ≥0) (rows : List (T×ℝ≥0)) (s : NativeSoftBodyHeapClosure.State order n) :
    (relax addr order admit p rows s).pops=s.pops := by
  induction rows generalizing s with
  | nil => rfl
  | cons row tail ih => exact ih _

omit [DecidableEq T] in
private theorem run_pops (rows : T→List (T×ℝ≥0)) (fuel : Nat) (s : NativeSoftBodyHeapClosure.State order n) :
    s.pops≤(run addr order admit rows fuel s).pops := by
  induction fuel generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    cases hit : NativeSoftBodyReadyHeap.winner order s.meter.heap with
    | none => simp [run,hit]
    | some pair =>
      obtain ⟨t,z⟩ := pair
      let next := relax addr order admit z (rows t) (pop addr order admit s t z)
      have count : next.pops=s.pops+1 := row_pops addr order admit ..
      simpa only [run,hit] using (show s.pops≤(run addr order admit rows k next).pops from
        (by have later := ih next; omega))

theorem productive (q : NativeSoftBodyReadyHeap.Heap order) (empty : Empty order q) (rows : T→List (T×ℝ≥0))
    (store : Storage n ℝ≥0) (xs : List T) (found : NativeSoftBodyFrontier.ReadyFrontier addr order admit store xs)
    (i : Fin n) (due : ready addr order admit store i=true) :
    0<(close addr order admit q rows store xs).pops := by
  obtain ⟨member,z,price_⟩ := (ready_iff addr order admit store i).mp due
  let s := start addr order admit q store xs
  have good : Good addr order admit s := (NativeSoftBodyHeapClosure.started_ready addr order admit q empty store xs found).1
  have best := NativeSoftBodyReadyHeap.winner_exact order good
  change _=RawRetirement.minimum (price addr admit store) order.entries.toList at best
  have sound := RawRetirement.minimum_spec (price addr admit store) order.entries.toList
  have size : 0<order.entries.size := by simpa using List.length_pos_of_mem member
  obtain ⟨k,width⟩ := Nat.exists_eq_succ_of_ne_zero size.ne'
  cases hit : NativeSoftBodyReadyHeap.winner order s.meter.heap with
  | none =>
    rw [←best,hit] at sound
    exact (by rw [sound (addr.decode i) member] at price_;contradiction)
  | some pair =>
    obtain ⟨t,v⟩ := pair
    change 0<(run addr order admit rows order.entries.size s).pops
    rw [width,run,hit]
    let next := relax addr order admit v (rows t) (pop addr order admit s t v)
    have count : next.pops=1 := row_pops addr order admit ..
    change 0<(run addr order admit rows k next).pops
    have after := run_pops addr order admit rows k next
    omega

end UndirectedSSSP.NativeSoftBodySurvivorReplay
