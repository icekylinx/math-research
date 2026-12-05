import NativeSoftBodyGrowingAt
import NativeSoftBodySparseOffers

/-! A numbered offer first consults its retained position, then its static
hanging-group directory. Only the chosen bin is touched. A suspended bin uses
its live cursor; the resting bin uses the current warm header or the cold
minimum. Pending notifications are consumed by the subsequent physical closure. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingInput
open NativeSoftBodyGrowingAt (Bank Session)
open NativeSoftBodyFusedRoster (Directory)
open NativeDonorBank (set read_set)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedIntake (GroupRow)

structure State (n m b : Nat) where
  bank : Bank n m b
  cold : HandledHeap.Queue m ℝ
  coldWork : Nat

def edit (s : Bank n m b) (a : NativeWarmCharges.Action m) : Bank n m b :=
  let next := NativeSoftBodyCountedMaster.step s.master a
  {s with master:=next.state,work:=s.work+next.work,installs:=s.installs+next.installs}

def park (s : Bank n m b) (i : Fin m) (x : Fin n) (v : ℝ) : Bank n m b :=
  let old : NativeDonorBank.Bank n m ℝ := ⟨s.base,s.shared.owners.position⟩
  let next := if ((s.base.get i).donor.key.get x).isNone then
    NativeDonorBank.attach old s.shared.owners.routes i x v else old
  let owners := {s.shared.owners with position:=next.position}
  {s with base:=next.bins,shared:={s.shared with owners:=owners},work:=s.work+2}

def reduce (s : Bank n m b) (i : Fin m) (x : Fin n) (v : ℝ) : Bank n m b :=
  let out := NativeSoftBodyPriorityUpdates.lower (s.base.get i) x v
  {s with base:=set s.base i out.1,work:=s.work+out.2}

def awake (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (row : GroupRow)
    (s : Bank n m b) (i : Fin m) (v : ℝ) :=
  match s.master.store.slots.get i with
  | some _ => edit s ⟨i,.offer v⟩
  | none =>
    match NativeSoftBodyFusedIntake.read owners headers row,NativeWarmInstall.minimum (s.base.get i) with
    | some h,some min_ =>
      if 0<row.width then
        edit s ⟨i,.install (NativeSoftBodyWarmOpenings.resident h row.left row.depth row.width min_ .tentative)⟩
      else s
    | _,_ => s

structure Result (n m b : Nat) where
  state : State n m b
  unplaced : Option (Fin n × ℝ)

def positioned (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (bank : Bank n m b)
    (group : Fin m) (x : Fin n) (v : ℝ) : Result n m b :=
  if bank.shared.owners.position.get x=some group then
    let row := d.rows.get group
    if row.depth≤cursor.previous then
      let after := awake owners headers row bank group v
      ⟨{s with bank:=after},if (after.master.store.slots.get group).isSome then none else some (x,v)⟩
    else
      match NativeWarmInstall.minimum (bank.base.get group) with
      | none => ⟨{s with bank:=bank},some (x,v)⟩
      | some low =>
        let lowered := NativeSoftBodySparseOffers.lower s.cold group low
        ⟨⟨bank,lowered.queue,s.coldWork+lowered.work⟩,none⟩
  else ⟨{s with bank:=bank},some (x,v)⟩

def resting (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b)
    (group : Fin m) (x : Fin n) (v : ℝ) (present : Bool) : Result n m b :=
  let bank := if present then reduce s.bank group x v else park s.bank group x v
  positioned owners headers d cursor s {bank with work:=bank.work+4} group x v

private theorem awake_carry (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (row : GroupRow)
    (s : Bank n m b) (i : Fin m) (v : ℝ) : (awake owners headers row s i v).shared.carry=s.shared.carry := by
  cases slot : s.master.store.slots.get i <;> cases h : NativeSoftBodyFusedIntake.read owners headers row <;>
    cases low : NativeWarmInstall.minimum (s.base.get i) <;> by_cases pos : 0<row.width <;>
    simp only [awake,slot,h,low,pos,ite_true,ite_false] <;> rfl

theorem resting_carry (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (i : Fin m) (x : Fin n)
    (v : ℝ) (present : Bool) : (resting owners headers d cursor s i x v present).state.bank.shared.carry=s.bank.shared.carry := by
  let bank := if present then reduce s.bank i x v else park s.bank i x v
  let checked := {bank with work:=bank.work+4}
  have original : checked.shared.carry=s.bank.shared.carry := by cases present <;> rfl
  change (positioned owners headers d cursor s checked i x v).state.bank.shared.carry=_
  by_cases assigned : checked.shared.owners.position.get x=some i
  · by_cases warm : (d.rows.get i).depth≤cursor.previous
    · simpa only [positioned,assigned,warm,ite_true] using
        (awake_carry owners headers (d.rows.get i) checked i v).trans original
    · cases low : NativeWarmInstall.minimum (checked.base.get i) <;>
        simpa only [positioned,assigned,warm,ite_true,ite_false,low] using original
  · simpa only [positioned,assigned,ite_false] using original

theorem conflict (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (i : Fin m) (x : Fin n) (v k : ℝ)
    (absent : s.bank.shared.owners.position.get x=none) (recorded : (s.bank.base.get i).donor.key.get x=some k) :
    let out := resting owners headers d cursor s i x v false
    out.unplaced=some (x,v) ∧ out.state.bank.base=s.bank.base ∧ out.state.bank.shared.carry=s.bank.shared.carry := by
  simp [resting,positioned,park,recorded,absent]

private theorem awake_base (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (row : GroupRow)
    (s : Bank n m b) (i : Fin m) (v : ℝ) :
    (awake owners headers row s i v).base=s.base ∧ (awake owners headers row s i v).active=s.active := by
  cases slot : s.master.store.slots.get i <;> cases h : NativeSoftBodyFusedIntake.read owners headers row <;>
    cases low : NativeWarmInstall.minimum (s.base.get i) <;> by_cases pos : 0<row.width <;>
    simp only [awake,slot,h,low,pos,ite_true,ite_false] <;> constructor <;> first | rfl | trivial

def Held (s : Bank n m b) : Prop :=
  ∀ i active,s.active.get i=some active → NativeSoftBodyGrowingLifecycle.Valid (s.base.get i) active.local_

theorem initialHeld (tree : MarkTree.Tree ℝ) (ticket : Fin n → MarkTree.Site tree) (base m : Nat)
    (carry : NativeSoftBodyFrontierTransaction.Carry n b) :
    Held (NativeSoftBodyGrowingAt.start tree ticket base m carry) := by
  intro i active mem
  simp [NativeSoftBodyGrowingAt.start,Vector.get] at mem

theorem positioned_fields (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (bank : Bank n m b)
    (i : Fin m) (x : Fin n) (v : ℝ) :
    let out := positioned owners headers d cursor s bank i x v
    out.state.bank.base=bank.base ∧ out.state.bank.active=bank.active := by
  by_cases assigned : bank.shared.owners.position.get x=some i
  · by_cases warm : (d.rows.get i).depth≤cursor.previous
    · simpa only [positioned,assigned,warm,ite_true] using awake_base owners headers (d.rows.get i) bank i v
    · cases low : NativeWarmInstall.minimum (bank.base.get i) <;>
        simp only [positioned,assigned,warm,ite_true,ite_false,low] <;> constructor <;> first | rfl | trivial
  · simp only [positioned,assigned,ite_false] <;> constructor <;> first | rfl | trivial

theorem park_away (s : Bank n m b) (i j : Fin m) (x : Fin n) (v : ℝ) (apart : j≠i) :
    (park s i x v).base.get j=s.base.get j := by
  let donors : NativeDonorBank.Bank n m ℝ := ⟨s.base,s.shared.owners.position⟩
  by_cases unused : ((s.base.get i).donor.key.get x).isNone=true
  · by_cases ok : NativeDonorBank.allowed donors s.shared.owners.routes i x=true
    · simp only [park,unused,ite_true,show NativeDonorBank.allowed
        (⟨s.base,s.shared.owners.position⟩ : NativeDonorBank.Bank n m ℝ) s.shared.owners.routes i x=true from ok,
        NativeDonorBank.attach,read_set,ite_eq_right apart]
    · simp only [park,unused,ite_true,NativeDonorBank.attach,show ¬NativeDonorBank.allowed
        (⟨s.base,s.shared.owners.position⟩ : NativeDonorBank.Bank n m ℝ) s.shared.owners.routes i x=true from ok,Bool.false_eq_true,ite_false]
  · simp [park,unused]

theorem resting_held (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (d : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m b) (held : Held s.bank)
    (i : Fin m) (free : s.bank.active.get i=none) (x : Fin n) (v : ℝ) (present : Bool) :
    Held (resting owners headers d cursor s i x v present).state.bank := by
  let bank := if present then reduce s.bank i x v else park s.bank i x v
  let checked := {bank with work:=bank.work+4}
  obtain ⟨bins,table⟩ := positioned_fields owners headers d cursor s checked i x v
  have unchanged : checked.active=s.bank.active := by cases present <;> rfl
  intro j active mem
  change (positioned owners headers d cursor s checked i x v).state.bank.active.get j=some active at mem
  rw [table,unchanged] at mem
  have apart : j≠i := by intro eq;subst j;rw [free] at mem;contradiction
  change NativeSoftBodyGrowingLifecycle.Valid
    ((positioned owners headers d cursor s checked i x v).state.bank.base.get j) active.local_
  rw [bins]
  have same : checked.base.get j=s.bank.base.get j := by
    cases present with
    | false => exact park_away s.bank i j x v apart
    | true => exact (read_set s.bank.base i j _).trans (ite_eq_right apart)
  rw [same]
  exact held j active mem

variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}
variable (body : Fin n→Option (Fin b)) (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
    (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (dir : Directory n p.width) (cursor : WarmCursor.Cursor)

def offer (at_ : At v p physical) (s : State n p.width b) (x : Fin n) (price : ℝ) : Result n p.width b :=
  let pos := s.bank.shared.owners.position.get x
  let slot := pos.orElse (fun _ => dir.membership.get x)
  let bank := {s.bank with work:=s.bank.work+2}
  match slot with
  | none => ⟨{s with bank:=bank},some (x,price)⟩
  | some i =>
    match bank.active.get i with
    | none => resting owners headers dir cursor {s with bank:=bank} i x price pos.isSome
    | some active =>
      let out := NativeSoftBodyGrowingDelivery.offer body bank.shared active.target i active.local_ x price
        compare src dir.donor.slots (NativeSoftBodyGrowingAt.frame owners at_)
      let next : Session n := ⟨active.target,out.1⟩
      let table := set bank.active i (some next)
      ⟨{s with bank:={bank with active:=table,shared:=out.2.1}},out.2.2⟩

theorem suspended (at_ : At v p physical) (s : State n p.width b) (x : Fin n) (price : ℝ)
    (i : Fin p.width) (active : Session n)
    (chosen : (s.bank.shared.owners.position.get x).orElse (fun _ => dir.membership.get x)=some i)
    (live : s.bank.active.get i=some active) :
    let out := offer body compare src owners headers dir cursor at_ s x price
    out.state.bank.master=s.bank.master ∧ out.state.cold=s.cold ∧
      ∃ next,out.state.bank.active.get i=some next ∧ next.target=active.target := by
  let out := NativeSoftBodyGrowingDelivery.offer body s.bank.shared active.target i active.local_ x price
    compare src dir.donor.slots (NativeSoftBodyGrowingAt.frame owners at_)
  let next : Session n := ⟨active.target,out.1⟩
  simp only [offer,chosen,live,read_set,ite_true,true_and]
  exact ⟨next,rfl,rfl⟩

end UndirectedSSSP.NativeSoftBodyGrowingInput
