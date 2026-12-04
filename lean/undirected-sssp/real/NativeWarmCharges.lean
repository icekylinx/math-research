import NativeWarmMaster
import NativeGroupLookup

/-! Aggregate physical master work across an arbitrary interleaving of groups,
offers, cache misses, and detaches. A residence installs three credits: at most
two cover failed corrections and one covers detachment. The code updates a single
slot and its actual heap handle; the sum of remaining credits is proof-only. -/

noncomputable section
namespace UndirectedSSSP.NativeWarmCharges

open HandledHeap (Queue Site liveSet)
open NativeWarmKeys (Key)
open NativeWarmResidency (Entry Status)
open NativeWarmMaster (Valid assign)
open HeapDeleteCost (workPotential)
open NativeCuts (Cut)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Store (n : Nat) where
  master : Queue n Key
  slots : Vector (Option Entry) n

structure Good (s : Store n) : Prop where
  valid : Valid s.master
  agrees : ∀ x, s.master.key.get x = (s.slots.get x).map Entry.key
  sound : ∀ x e, s.slots.get x = some e → e.Sound

def empty (n : Nat) : Store n := ⟨HandledHeap.blank n Key,Vector.replicate n none⟩

theorem empty_good (n : Nat) : Good (empty n) :=
  ⟨NativeWarmMaster.blank_valid n,by simp [empty,HandledHeap.blank,Vector.get],by simp [empty,Vector.get]⟩

inductive Command where
  | install (entry : Entry)
  | offer (value : ℝ)
  | reject (nominal : ℝ) (cut : Cut ℝ)
  | detach

structure Action (n : Nat) where
  group : Site n
  op : Command

def choose (slot : Option Entry) (op : Command) : Option Entry × Nat :=
  match slot,op with
  | none,.install e => (some {e with status := .tentative},1)
  | some e,.offer value => (some (e.reduce value),0)
  | some e,.reject base cut =>
    if e.status.uncorrected then (some (e.reject base cut),0) else (some e,0)
  | _,.detach => (none,0)
  | _,_ => (slot,0)

structure Result (n : Nat) where
  state : Store n
  work : Nat
  installs : Nat

def step (P : Nat) (s : Store n) (a : Action n) : Result n :=
  let update := choose (s.slots.get a.group) a.op
  let physical := assign P s.master a.group (update.1.map Entry.key)
  ⟨⟨physical.queue,s.slots.set a.group.val update.1 a.group.isLt⟩,physical.work+1,update.2⟩

/-- Only a newly installed group needs a positive width; only a freshly failed
winner needs the three-cell certificate. Native stack and higher-LCA observations
supply the latter via the corresponding residency theorems. -/
def Admissible (slot : Option Entry) (op : Command) : Prop :=
  match slot,op with
  | none,.install e => 0 < e.width
  | some e,.reject base cut => e.status.uncorrected=true → (e.reject base cut).Sound
  | _,_ => True

def reserve : Option Entry → Nat
  | none => 0
  | some e => e.status.credit+1

def balance (s : Store n) : Nat := ∑ x : Site n, reserve (s.slots.get x)

private theorem stored (table : Vector A n) (x y : Site n) (v : A) :
    (table.set x.val v x.isLt).get y = if y=x then v else table.get y := by
  by_cases same : y=x
  · subst y; exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt (fun h => same (Fin.ext h.symm))

private theorem balance_change (s : Store n) (a : Action n) (P : Nat) :
    balance (step P s a).state + reserve (s.slots.get a.group) =
      balance s + reserve (choose (s.slots.get a.group) a.op).1 := by
  let F (x : Site n) := reserve ((step P s a).state.slots.get x)
  let G (x : Site n) := reserve (s.slots.get x)
  have away : ∀ x ≠ a.group, F x=G x := by
    intro x ne
    change reserve ((s.slots.set a.group.val (choose (s.slots.get a.group) a.op).1 a.group.isLt).get x) = _
    rw [stored,ite_eq_right ne]
  have same : F a.group = reserve (choose (s.slots.get a.group) a.op).1 := by
    change reserve ((s.slots.set a.group.val (choose (s.slots.get a.group) a.op).1 a.group.isLt).get a.group) = _
    rw [stored,ite_eq_left rfl]
  have rest : ∑ x ∈ Finset.univ.erase a.group, F x = ∑ x ∈ Finset.univ.erase a.group, G x :=
    Finset.sum_congr rfl (fun x mem => away x (Finset.mem_erase.mp mem).1)
  have before := Finset.sum_erase_add (s:=Finset.univ) G (Finset.mem_univ a.group)
  have after := Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ a.group)
  change (∑ x, F x) + G a.group = (∑ x, G x) + _
  omega

private theorem choice_valid {slot : Option Entry} (op : Command)
    (good : ∀ e, slot=some e → e.Sound) (actual : Admissible slot op) :
    ∀ e, (choose slot op).1=some e → e.Sound := by
  cases slot with
  | none =>
    cases op with
    | install fresh => intro e h; obtain rfl := Option.some.inj h; exact ⟨actual,trivial⟩
    | offer | reject | detach => simp [choose]
  | some resident =>
    have valid := good resident rfl
    cases op with
    | install => exact good
    | offer value => intro e h; obtain rfl := Option.some.inj h; exact (NativeWarmResidency.reduce_sound _ valid _).1
    | reject base cut =>
      by_cases eligible : resident.status.uncorrected=true
      · simp [choose,eligible,actual eligible]
      · simp [choose,eligible,valid]
    | detach => simp [choose]

private theorem charge_change {s : Store n} (good : Good s) (a : Action n) (P : Nat) :
    let slot := s.slots.get a.group
    let update := choose slot a.op
    let physical := assign P s.master a.group (update.1.map Entry.key)
    reserve update.1 + (if physical.rebuild then 1 else 0) ≤ reserve slot + 3*update.2 := by
  obtain ⟨x,op⟩ := a
  dsimp only
  have same := good.agrees x
  cases old : s.slots.get x with
  | none => cases op <;> simp [choose,assign,same,old,reserve,Status.credit]
  | some e =>
    have sound := good.sound x e old
    cases op with
    | install ignored => simp [choose,assign,same,old]
    | detach => simp [choose,assign,same,old,reserve]
    | offer v =>
      have down := (NativeWarmResidency.reduce_sound e sound v).2
      have credit := NativeWarmResidency.reduce_credit e v
      simp [choose,assign,same,old,down,reserve,credit]
    | reject base cut =>
      by_cases fresh : e.status.uncorrected=true
      · have paid := NativeWarmResidency.reject_credit e sound base cut fresh
        by_cases down : (e.reject base cut).key ≤ e.key <;> simp [choose,assign,same,old,fresh,down,reserve] <;> omega
      · simp [choose,assign,same,old,fresh]

def unit (P : Nat) := 257*(P.log2+1)
def energy (P : Nat) (s : Store n) := workPotential s.master.forest + unit P * balance s

/-- Each actual hook above constant work is paid by the three credits created on
an actual vacant-to-resident transition. Repeated raw decreases are unrestricted. -/
theorem step_paid {s : Store n} (good : Good s) (a : Action n) (P : Nat)
    (bounds : (liveSet s.master.forest).card ≤ P) (actual : Admissible (s.slots.get a.group) a.op) :
    let out := step P s a
    Good out.state ∧ out.work + energy P out.state ≤ energy P s + 31 + unit P*(3*out.installs) := by
  let update := choose (s.slots.get a.group) a.op
  let physical := assign P s.master a.group (update.1.map Entry.key)
  obtain ⟨valid,reads,cost⟩ := NativeWarmMaster.assign_spec good.valid P bounds a.group (update.1.map Entry.key)
  have ok := choice_valid a.op (good.sound a.group) actual
  refine ⟨⟨valid,?_,?_⟩,?_⟩
  · intro y
    change physical.queue.key.get y = ((s.slots.set a.group.val update.1 a.group.isLt).get y).map Entry.key
    rw [stored,reads]
    by_cases same : y=a.group <;> simp [same,good.agrees]
  · intro y e current
    change (s.slots.set a.group.val update.1 a.group.isLt).get y=some e at current
    rw [stored] at current
    by_cases same : y=a.group
    · exact ok e (by simpa [same] using current)
    · exact good.sound y e (by simpa [same] using current)
  · have saved := balance_change s a P
    have flag := charge_change good a P
    change reserve update.1 + (if physical.rebuild then 1 else 0) ≤
      reserve (s.slots.get a.group) + 3*update.2 at flag
    change balance (step P s a).state + reserve (s.slots.get a.group) = balance s + reserve update.1 at saved
    let indicator := if physical.rebuild then 1 else 0
    have conservation : balance (step P s a).state + indicator ≤ balance s + 3*update.2 := by dsimp [indicator]; omega
    have paid := Nat.mul_le_mul_left (unit P) conservation
    rw [Nat.mul_add,Nat.mul_add] at paid
    change physical.work + workPotential physical.queue.forest ≤ workPotential s.master.forest + 30 +
      (if physical.rebuild then unit P else 0) at cost
    have resolve : unit P * indicator = if physical.rebuild then unit P else 0 := by
      cases flag : physical.rebuild <;> simp [indicator,flag]
    rw [resolve] at paid
    change (physical.work+1) + (workPotential physical.queue.forest + unit P * balance (step P s a).state) ≤
      (workPotential s.master.forest + unit P * balance s) + 31 + unit P*(3*update.2)
    omega

def run (P : Nat) (s : Store n) : List (Action n) → Result n
  | [] => ⟨s,0,0⟩
  | a::tail =>
    let first := step P s a
    let later := run P first.state tail
    ⟨later.state,first.work+later.work,first.installs+later.installs⟩

def Legal (P : Nat) (s : Store n) : List (Action n) → Prop
  | [] => True
  | a::tail => (liveSet s.master.forest).card ≤ P ∧ Admissible (s.slots.get a.group) a.op ∧
      Legal P (step P s a).state tail

theorem run_paid {s : Store n} (good : Good s) (P : Nat) (actions : List (Action n))
    (actual : Legal P s actions) :
    let out := run P s actions
    Good out.state ∧ out.work + energy P out.state ≤ energy P s + 31*actions.length + unit P*(3*out.installs) := by
  induction actions generalizing s with
  | nil => simp [run,good]
  | cons a tail ih =>
    obtain ⟨first,paid⟩ := step_paid good a P actual.1 actual.2.1
    obtain ⟨later,next⟩ := ih first actual.2.2
    refine ⟨later,?_⟩
    simp only [run,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

end UndirectedSSSP.NativeWarmCharges
