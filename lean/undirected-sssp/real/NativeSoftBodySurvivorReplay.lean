import NativeSoftBodyWakeBank
import NativeSoftBodyFastRows

/-! A one-ticket survivor cohort can test its exact indexed deadline at the
hook before reentering the ready heap. A rejected cohort stays resident
across the callback. Each one-ticket cohort that actually reenters pays
its replay from an actual pop in this invocation. -/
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

def guard (xs : List (Fin n)) (ready : Fin n→Bool) : Bool :=
  match xs with
  | [] => false
  | [x] => ready x
  | _::_::_ => true

def wake (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) : Option (Fin b) :=
  (select p root body).filter fun j => guard (p.bank.pending.get j) ready

theorem present (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) (j : Fin b)
    (atRoot : select p root body=some j) {i : Fin n} (mem : i∈p.bank.pending.get j) (due : ready i=true) :
    wake p root body ready=some j := by
  simp only [wake,atRoot,Option.filter_some]
  cases xs : p.bank.pending.get j with
  | nil => simp [xs] at mem
  | cons x tail =>
    cases tail with
    | nil =>
      obtain rfl : i=x := by simpa only [xs,List.mem_singleton] using mem
      simp [guard,due]
    | cons => rfl

theorem single (p : Page n b) (root : Nat) (body : Option (Fin b)) (ready : Fin n→Bool) {i : Fin n}
    (out : (take (wake p root body ready) p).1=[i]) : ready i=true := by
  cases choice : select p root body with
  | none => simp [take,wake,choice] at out
  | some j =>
    by_cases ok : guard (p.bank.pending.get j) ready
    · have one : p.bank.pending.get j=[i] := by simpa [take,wake,choice,Option.filter_some,ok,NativeSoftBodyPending.take] using out
      simpa [one,guard] using ok
    · simp [take,wake,choice,Option.filter_some,ok] at out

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
