import NativeReadyFrames

/-! An asynchronous batch comes from the purchased physical rows. Its direct
finite bank keeps the least raw price. A reusable bit and a sparse list emit
each touched address once, even when several receipts or successive physical
deliveries decrease the same ticket before its next observation. -/

noncomputable section
namespace UndirectedSSSP.NativeCoalescedReceipts

open scoped NNReal
open NativeCuts (Cut)
open IndexedPassiveRetirement (Addressing Storage)
open ClosedPhysicalRoot (Ports)
open PhysicalBusiness (Body GraphRows)
open NativeDonorBank (set read_set)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} {n a r : Nat} {graph : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

structure Buffer (n : Nat) where
  marks : Vector Bool n
  touched : List (Fin n)

structure Good (b : Buffer n) : Prop where
  unique : b.touched.Nodup
  marked : ∀ i, b.marks.get i=true ↔ i∈b.touched

def blank (n : Nat) : Buffer n := ⟨Vector.replicate n false,[]⟩

theorem blank_good (n : Nat) : Good (blank n) := ⟨.nil,by simp [blank,Vector.get]⟩

def touch (b : Buffer n) (i : Fin n) : Buffer n :=
  if b.marks.get i then b else ⟨set b.marks i true,i::b.touched⟩

private theorem touched {b : Buffer n} (good : Good b) (i : Fin n) :
    Good (touch b i) ∧ (∀ j, j∈(touch b i).touched ↔ j=i ∨ j∈b.touched) ∧
      (touch b i).touched.length≤b.touched.length+1 := by
  cases mark : b.marks.get i with
  | true =>
    rw [touch,ite_eq_left mark]
    refine ⟨good,?_,by omega⟩
    intro j
    exact ⟨Or.inr,fun h => h.elim (fun ij => ij ▸ (good.marked i).mp mark) id⟩
  | false =>
    have fresh : i∉b.touched := fun hit => by simpa [mark] using (good.marked i).mpr hit
    rw [touch,ite_eq_right (by simp [mark])]
    refine ⟨⟨List.nodup_cons.mpr ⟨fresh,good.unique⟩,?_⟩,fun j => List.mem_cons,by simp⟩
    intro j
    by_cases eq : j=i <;> simp [read_set,eq,good.marked]

def collect (addr : Addressing T n) (receipts : List T) (b : Buffer n) : Buffer n :=
  receipts.foldl (fun s x => touch s (addr.slot x)) b

theorem collected (addr : Addressing T n) (receipts : List T) {b : Buffer n} (good : Good b) :
    let done := collect addr receipts b
    Good done ∧ (∀ j, j∈done.touched ↔ j∈b.touched ∨ ∃ x∈receipts, addr.slot x=j) ∧
      done.touched.length≤b.touched.length+receipts.length ∧ done.touched.length≤n := by
  induction receipts generalizing b with
  | nil => simpa [collect] using (show Good b ∧ b.touched.length≤n from
      ⟨good,by simpa using good.unique.length_le_card⟩)
  | cons x xs ih =>
    obtain ⟨head,mem,inc⟩ := touched good (addr.slot x)
    obtain ⟨tail,remaining,bound,capacity⟩ := ih head
    refine ⟨tail,?_,?_,capacity⟩
    case refine_2 =>
      change (collect addr xs (touch b (addr.slot x))).touched.length≤b.touched.length+(xs.length+1)
      omega
    intro j
    rw [show (collect addr (x::xs) b)=(collect addr xs (touch b (addr.slot x))) from rfl,remaining,mem]
    simp only [List.mem_cons]
    grind

/-- Clear only the emitted addresses, so the same allocated mark array is
usable for the next observation. -/
def clear (b : Buffer n) : Buffer n := ⟨b.touched.foldl (fun marks i => set marks i false) b.marks,[]⟩

private theorem reset (xs : List (Fin n)) (marks : Vector Bool n) (i : Fin n) :
    (xs.foldl (fun s j => set s j false) marks).get i=if i∈xs then false else marks.get i := by
  induction xs generalizing marks with
  | nil => simp
  | cons j tail ih =>
    simp only [List.foldl_cons,ih,read_set,List.mem_cons]
    by_cases h : i=j <;> by_cases t : i∈tail <;> simp [h,t]

theorem cleared {b : Buffer n} (good : Good b) : Good (clear b) := by
  refine ⟨.nil,?_⟩
  intro i
  simp only [clear,reset,List.not_mem_nil,iff_false]
  by_cases hit : i∈b.touched <;> simp [hit,good.marked]

/-- Reading the final bank at a dirty address yields its unique current
physical price even when several earlier writes hit the same slot. -/
def entries (b : Buffer n) (store : Storage n ℝ≥0) : List (Fin n × ℝ≥0) :=
  b.touched.filterMap fun i => (store.raw.get i).map (i,·)

theorem entry_exact (b : Buffer n) (store : Storage n ℝ≥0) (i : Fin n) (p : ℝ≥0) :
    (i,p)∈entries b store ↔ i∈b.touched ∧ store.raw.get i=some p := by
  simp [entries,List.mem_filterMap,Option.map_eq_some_iff]

theorem entry_slots {b : Buffer n} (good : Good b) (store : Storage n ℝ≥0) :
    ((entries b store).map Prod.fst).Sublist b.touched ∧ ((entries b store).map Prod.fst).Nodup := by
  have sub (xs : List (Fin n)) : ((xs.filterMap fun i => (store.raw.get i).map (i,·)).map Prod.fst).Sublist xs := by
    induction xs with
    | nil => exact .slnil
    | cons i rest ih =>
      cases price : store.raw.get i with
      | none => simpa [price] using ih.cons i
      | some p => simpa [price] using ih.cons_cons i
  exact ⟨sub b.touched,good.unique.sublist (sub b.touched)⟩

variable [DecidableEq T] {ports : Ports A T} {rows : GraphRows graph point}

/-- Preserve unflushed addresses across independently purchased buckets. -/
def receive (addr : Addressing T n) (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    (handle : A) (key : ℝ) (serial : Nat) (snapshot : Body T) (front : ProxyCalendar.Fire → Cut ℝ)
    (store : Storage n ℝ≥0) (prior : Buffer n) :=
  let fire := ClosedPhysicalRoot.event ports handle key serial
  let sent := NativePassiveDeltas.deliver addr dispatch handle fire snapshot front store
  (sent,collect addr sent.receipts prior)

theorem received (addr : Addressing T n) (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    (handle : A) (key : ℝ) (serial : Nat) (snapshot : Body T) (front : ProxyCalendar.Fire → Cut ℝ)
    (store : Storage n ℝ≥0) (valid : store.view addr=snapshot.bank) (prior : Buffer n) (good : Good prior) :
    let fire := ClosedPhysicalRoot.event ports handle key serial
    let out := receive addr dispatch handle key serial snapshot front store prior
    let body := (rows.deliver fire front snapshot).1
    Good out.2 ∧ (out.1.storage.view addr = body.bank) ∧
      (∀ x, body.bank.raw x≠snapshot.bank.raw x → addr.slot x∈out.2.touched) ∧
      (∀ x z, (addr.slot x,z)∈entries out.2 out.1.storage ↔
        (addr.slot x∈prior.touched ∨ x∈out.1.receipts) ∧ body.bank.raw x=some z) ∧
      out.2.touched.length≤prior.touched.length+out.1.receipts.length := by
  let fire := ClosedPhysicalRoot.event ports handle key serial
  let out := NativePassiveDeltas.deliver addr dispatch handle fire snapshot front store
  have sent := NativePassiveDeltas.deliver_exact addr dispatch handle key serial snapshot front store valid
  change NativePassiveDeltas.Delivery.Step addr ⟨(snapshot,[]),store,[]⟩ out (rows.deliver fire front snapshot) at sent
  obtain ⟨ok,membership,length,_⟩ := collected addr out.receipts good
  have same : out.storage.view addr=(rows.deliver fire front snapshot).1.bank := sent.valid.trans
    (congrArg (fun b : Body T × List ScalarExecution.Proposal => b.1.bank) sent.physical)
  refine ⟨ok,same,?_,?_,length⟩
  · intro x change_
    apply (membership _).mpr
    apply Or.inr
    refine ⟨x,?_,rfl⟩
    by_contra absent
    apply change_
    rw [←sent.physical]
    exact sent.raw x absent
  · intro x z
    change (addr.slot x,z)∈entries (collect addr out.receipts prior) out.storage ↔
      (addr.slot x∈prior.touched ∨ x∈out.receipts) ∧ (rows.deliver fire front snapshot).1.bank.raw x=some z
    rw [entry_exact,membership]
    have num : out.storage.raw.get (addr.slot x)=(rows.deliver fire front snapshot).1.bank.raw x :=
      congrArg (fun b : RawRetirement.Bank T ℝ≥0 => b.raw x) same
    change (_ ∧ out.storage.raw.get (addr.slot x)=some z) ↔ _ ∧ (rows.deliver fire front snapshot).1.bank.raw x=some z
    rw [num]
    apply and_congr_left
    intro _
    exact or_congr_right ⟨fun ⟨t,mem,eq⟩ => addr.slot_injective eq ▸ mem,fun mem => ⟨x,mem,rfl⟩⟩

end UndirectedSSSP.NativeCoalescedReceipts
