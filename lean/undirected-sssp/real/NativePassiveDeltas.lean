import IndexedPassiveRetirement

/-! Maintain the finite raw bank while visiting the current callback's
actual writer buckets. A receipt adds its target to the dirty list at the
same point that the selected row is executed. -/

noncomputable section

namespace UndirectedSSSP.NativePassiveDeltas

open scoped NNReal
open NativeCuts (Cut Clock)
open IndexedPassiveRetirement (Addressing Storage TicketOrder Cursor)
open PhysicalBusiness (Body Row Batch GraphRows)
open ClosedPhysicalRoot (Ports Book)
open ProxyCalendar (Fire)
open ScalarExecution (Proposal)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n : Nat} {T A V E : Type*} [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 E} {point : T → V}

structure Delivery (T : Type*) (n : Nat) where
  physical : Body T × List Proposal
  storage : Storage n ℝ≥0
  receipts : List T

def Delivery.Valid (addr : Addressing T n) (out : Delivery T n) : Prop :=
  out.storage.view addr = out.physical.1.bank

structure Delivery.Step (addr : Addressing T n) (previous next : Delivery T n)
    (reference : Body T × List Proposal) : Prop where
  physical : next.physical = reference
  valid : next.Valid addr
  receipts : ∀ x ∈ previous.receipts, x ∈ next.receipts
  raw : ∀ x, x ∉ next.receipts → next.physical.1.bank.raw x = previous.physical.1.bank.raw x
  done : next.physical.1.bank.done = previous.physical.1.bank.done

private theorem set_raw (addr : Addressing T n) (storage : Storage n ℝ≥0) (x : T) (z : ℝ≥0) :
    (storage.write addr x z).view addr =
      ⟨RawRetirement.write (storage.view addr).raw x z,(storage.view addr).done⟩ := by
  simp only [Storage.view,RawRetirement.Bank.mk.injEq]
  refine ⟨?_,rfl⟩
  funext t
  by_cases same : t=x
  · subst t
    rw [RawRetirement.write,ite_eq_left rfl]
    exact Vector.getElem_set_self (addr.slot x).isLt
  · have ne : (addr.slot x).val ≠ (addr.slot t).val := fun eq => same (addr.slot_injective (Fin.ext eq.symm))
    rw [RawRetirement.write,ite_eq_right same]
    exact Vector.getElem_set_ne (addr.slot x).isLt (addr.slot t).isLt ne

/-- Record the destination only when a purchased row writes the raw
bank, replacing that raw slot in the direct finite store. -/
def row (addr : Addressing T n) (z : ℝ≥0) (front : Fire → Cut ℝ) {source : T}
    (part : Row g point source) (current : Delivery T n) : Delivery T n :=
  match part with
  | .physical dest _ weight _ .receipt =>
    let next := current.storage.write addr dest (z+weight)
    ⟨({current.physical.1 with bank := next.view addr},current.physical.2),next,dest::current.receipts⟩
  | other => {current with physical := PhysicalBusiness.row z front other current.physical}

private theorem row_step (addr : Addressing T n) (z : ℝ≥0) (front : Fire → Cut ℝ) {source : T}
    (part : Row g point source) (current : Delivery T n) (valid : current.Valid addr) :
    Delivery.Step addr current (row addr z front part current) (PhysicalBusiness.row z front part current.physical) := by
  cases part with
  | physical dest id weight edge which =>
    cases which
    case receipt =>
      have stored := set_raw addr current.storage dest (z+weight)
      rw [show current.storage.view addr = current.physical.1.bank from valid] at stored
      refine ⟨?_,rfl,fun x hit => List.mem_cons_of_mem _ hit,?_,?_⟩
      · simp only [row,PhysicalBusiness.row,PhysicalBusiness.put,stored]
      · intro t absent
        have ne : t ≠ dest := fun eq => absent (List.mem_cons.mpr (.inl eq))
        simp only [row,stored,RawRetirement.write,ite_eq_right ne]
      · simp only [row,stored]
    case direct => exact ⟨rfl,valid,fun _ h => h,fun _ _ => rfl,rfl⟩
    case exterior => exact ⟨rfl,valid,fun _ h => h,fun _ _ => rfl,rfl⟩
  | scalar | hostWake => exact ⟨rfl,valid,fun _ h => h,fun _ _ => rfl,rfl⟩

private theorem all_rows (addr : Addressing T n) (z : ℝ≥0) (front : Fire → Cut ℝ) {source : T}
    (parts : List (Row g point source)) (current : Delivery T n) (valid : current.Valid addr) :
    Delivery.Step addr current (parts.foldl (fun s part => row addr z front part s) current)
      (parts.foldl (fun s part => PhysicalBusiness.row z front part s) current.physical) := by
  induction parts generalizing current with
  | nil => exact ⟨rfl,valid,fun _ h => h,fun _ _ => rfl,rfl⟩
  | cons part rest ih =>
    have head := row_step addr z front part current valid
    have tail := ih (row addr z front part current) head.valid
    refine ⟨?_,tail.valid,fun x found => tail.receipts x (head.receipts x found),?_,tail.done.trans head.done⟩
    · simp only [List.foldl_cons,tail.physical,head.physical]
    · intro x missing
      exact (tail.raw x missing).trans (head.raw x (fun h => missing (tail.receipts x h)))

/-- Use the same fixed snapshot for all eligible donors and the same
evolving once-only flags as PhysicalBusiness.send. -/
def send (addr : Addressing T n) (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ)
    (current : Delivery T n) (batch : Batch g point) : Delivery T n :=
  match PhysicalBusiness.source batch c snapshot current.physical.1 with
  | none => current
  | some (z,flags) =>
    let running := {current with physical := ({current.physical.1 with spent := flags},current.physical.2)}
    batch.rows.foldl (fun s part => row addr z front part s) running

private theorem send_step (addr : Addressing T n) (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ)
    (current : Delivery T n) (valid : current.Valid addr) (batch : Batch g point) :
    Delivery.Step addr current (send addr c snapshot front current batch)
      (PhysicalBusiness.send c snapshot front current.physical batch) := by
  cases selected : PhysicalBusiness.source batch c snapshot current.physical.1 with
  | none =>
    simp only [send,PhysicalBusiness.send,selected]
    exact ⟨rfl,valid,fun _ h => h,fun _ _ => rfl,rfl⟩
  | some received =>
    obtain ⟨z,flags⟩ := received
    simp only [send,PhysicalBusiness.send,selected]
    have result := all_rows addr z front batch.rows
      {current with physical := ({current.physical.1 with spent := flags},current.physical.2)} valid
    exact ⟨result.physical,result.valid,result.receipts,result.raw,result.done⟩

private theorem all_batches (addr : Addressing T n) (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ)
    (writers : List (BusinessIndex.Entry g point)) (current : Delivery T n) (valid : current.Valid addr) :
    Delivery.Step addr current (writers.foldl (fun s batch => send addr c snapshot front s batch.1) current)
      (writers.foldl (fun s batch => PhysicalBusiness.send c snapshot front s batch.1) current.physical) := by
  induction writers generalizing current with
  | nil => exact ⟨rfl,valid,fun _ h => h,fun _ _ => rfl,rfl⟩
  | cons writer rest ih =>
    have head := send_step addr c snapshot front current valid writer.1
    have tail := ih (send addr c snapshot front current writer.1) head.valid
    refine ⟨?_,tail.valid,fun x found => tail.receipts x (head.receipts x found),?_,tail.done.trans head.done⟩
    · simp only [List.foldl_cons,tail.physical,head.physical]
    · intro x missing
      exact (tail.raw x missing).trans (head.raw x (fun h => missing (tail.receipts x h)))

/-- Visit only the literal physical and ready buckets of this callback.
The returned raw store includes exactly its real receipt writes. -/
def deliver {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (addr : Addressing T n) (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    (handle : A) (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ)
    (storage : Storage n ℝ≥0) : Delivery T n :=
  let selected := IndexedNativeCalendar.pick dispatch.table (dispatch.physical handle) (dispatch.ready handle)
  selected.foldl (fun state batch => send addr c snapshot front state batch.1) ⟨(snapshot,[]),storage,[]⟩

theorem deliver_exact {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (addr : Addressing T n) (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    (handle : A) (key : ℝ) (serial : Nat) (snapshot : Body T) (front : Fire → Cut ℝ)
    (storage : Storage n ℝ≥0) (bank : storage.view addr = snapshot.bank) :
    let fire := ClosedPhysicalRoot.event ports handle key serial
    let result := deliver addr dispatch handle fire snapshot front storage
    Delivery.Step addr ⟨(snapshot,[]),storage,[]⟩ result (rows.deliver fire front snapshot) := by
  let fire := ClosedPhysicalRoot.event ports handle key serial
  have exactWork := all_batches addr fire snapshot front
    (IndexedNativeCalendar.pick dispatch.table (dispatch.physical handle) (dispatch.ready handle))
    ⟨(snapshot,[]),storage,[]⟩ bank
  change Delivery.Step addr ⟨(snapshot,[]),storage,[]⟩ (deliver addr dispatch handle fire snapshot front storage)
    (rows.deliver fire front snapshot)
  rw [← IndexedNativeCalendar.deliver_same dispatch handle key serial snapshot front]
  exact exactWork


section TaggedCuts

variable {t : Nat}

abbrev Timed (T : Type*) := T × ℝ

def admitted (compare : DecidableLE ℝ) (cut : Cut ℝ) (price : ℝ) : Bool :=
  if cut.closed then @decide _ (compare price cut.endpoint) else !(@decide _ (compare cut.endpoint price))

theorem admitted_iff (compare : DecidableLE ℝ) (cut : Cut ℝ) (price : ℝ) :
    admitted compare cut price = true ↔ cut.Admits price := by
  cases h : cut.closed
  · simp [admitted,Cut.Admits,h]
  · simp [admitted,Cut.Admits,h]

structure Prefix (T : Type*) where
  arrived : List (Timed T)
  pending : List (Timed T)
  tests : Nat

/-- Pop the earliest newly admitted keys and leave the first later one
in the persistent bucket. A boundary test is charged just once. -/
def advance (compare : DecidableLE ℝ) (cut : Cut ℝ) : List (Timed T) → Prefix T
  | [] => ⟨[],[],0⟩
  | entry::rest =>
    if admitted compare cut entry.2 then
      let tail := advance compare cut rest
      ⟨entry::tail.arrived,tail.pending,tail.tests+1⟩
    else ⟨[],entry::rest,1⟩

abbrev Sorted (entries : List (Timed T)) : Prop :=
  entries.Pairwise (fun x y => x.2 ≤ y.2)

omit [DecidableEq T] in
theorem advance_exact (compare : DecidableLE ℝ) (cut : Cut ℝ) (entries : List (Timed T))
    (sorted : Sorted entries) :
    let out := advance compare cut entries
    out.arrived = entries.filter (fun p => admitted compare cut p.2) ∧
    out.pending = entries.filter (fun p => !admitted compare cut p.2) ∧
    out.tests ≤ out.arrived.length+1 := by
  induction entries with
  | nil => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | cons entry rest ih =>
    rcases List.pairwise_cons.mp sorted with ⟨least,tail⟩
    cases ready : admitted compare cut entry.2 with
    | false =>
      have missing : ∀ p ∈ rest, admitted compare cut p.2 = false := by
        intro p member
        apply Bool.eq_false_of_not_eq_true
        intro due
        have before := (admitted_iff compare cut _).mpr
          (cut.downward (least _ member) ((admitted_iff compare cut _).mp due))
        simp [ready] at before
      have empty : rest.filter (fun p => admitted compare cut p.2) = [] :=
        List.filter_eq_nil_iff.mpr (fun p member => by simp [missing p member])
      have preserved : rest.filter (fun p => !admitted compare cut p.2) = rest :=
        List.filter_eq_self.mpr (fun p member => by simp [missing p member])
      simp [advance,ready,empty,preserved]
    | true =>
      obtain ⟨now,left,tests⟩ := ih tail
      simp only [advance,ready,ite_true,List.filter_cons,Bool.not_true,List.length_cons]
      exact ⟨congrArg (entry::·) now,left,by omega⟩

structure Sweep (T : Type*) (t : Nat) where
  pending : Vector (List (Timed T)) t
  arrived : List (Fin t × Timed T)
  tests : Nat

/-- Query only the tag addresses whose inherited cuts advanced. Each
visited bucket pays its emitted prefix and at most one closing test. -/
def sweep (compare : DecidableLE ℝ) (cut : Fin t → Cut ℝ) :
    List (Fin t) → Vector (List (Timed T)) t → Sweep T t
  | [],pending => ⟨pending,[],0⟩
  | j::rest,pending =>
    let released := advance compare (cut j) (pending.get j)
    let next := sweep compare cut rest (pending.set j.val released.pending j.isLt)
    ⟨next.pending,released.arrived.map (j, ·) ++ next.arrived,released.tests+next.tests⟩

omit [DecidableEq T] in
private theorem set_bucket (pending : Vector (List (Timed T)) t) (entry : List (Timed T)) (j i : Fin t) :
    (pending.set j.val entry j.isLt).get i = if i=j then entry else pending.get i := by
  by_cases same : i=j
  · subst i
    rw [ite_eq_left rfl]
    exact Vector.getElem_set_self j.isLt
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne j.isLt i.isLt (fun eq => same (Fin.ext eq.symm))

omit [DecidableEq T] in
theorem sweep_exact (compare : DecidableLE ℝ) (cut : Fin t → Cut ℝ) (tags : List (Fin t))
    (distinct : tags.Nodup) (pending : Vector (List (Timed T)) t) (sorted : ∀ j, Sorted (pending.get j)) :
    let out := sweep compare cut tags pending
    (∀ j p, (j,p) ∈ out.arrived ↔ j ∈ tags ∧ p ∈ pending.get j ∧ (cut j).Admits p.2) ∧
    (∀ j, out.pending.get j =
      if j ∈ tags then (pending.get j).filter (fun p => !admitted compare (cut j) p.2) else pending.get j) ∧
    out.tests ≤ out.arrived.length+tags.length := by
  induction tags generalizing pending with
  | nil => simp [sweep]
  | cons tag rest ih =>
    obtain ⟨fresh,distinctRest⟩ := List.nodup_cons.mp distinct
    let segment := advance compare (cut tag) (pending.get tag)
    let next := pending.set tag.val segment.pending tag.isLt
    obtain ⟨arrives,remains,tests⟩ := advance_exact compare (cut tag) (pending.get tag) (sorted tag)
    change segment.arrived = _ at arrives
    change segment.pending = _ at remains
    change segment.tests ≤ segment.arrived.length+1 at tests
    have nextSorted (j : Fin t) : Sorted (next.get j) := by
      rw [show next.get j = _ from set_bucket pending segment.pending tag j]
      by_cases same : j=tag
      · subst j
        rw [ite_eq_left rfl,remains]
        exact (sorted tag).filter _
      · rw [ite_eq_right same]
        exact sorted j
    obtain ⟨tailArrives,tailRemains,tailTests⟩ := ih distinctRest next nextSorted
    refine ⟨?_,?_,?_⟩
    · intro j p
      change (j,p) ∈ segment.arrived.map (tag, ·) ++ (sweep compare cut rest next).arrived ↔ _
      rw [List.mem_append,tailArrives]
      by_cases same : j=tag
      · subst j
        have eq : (tag,p) ∈ segment.arrived.map (tag, ·) ↔ p ∈ segment.arrived := by simp
        rw [eq,arrives,List.mem_filter,admitted_iff compare (cut tag) p.2]
        simp [fresh]
      · have absent : (j,p) ∉ segment.arrived.map (tag, ·) := by
          intro seen
          obtain ⟨_,_,equal⟩ := List.mem_map.mp seen
          exact same (congrArg Prod.fst equal.symm)
        have untouched : next.get j = pending.get j := by simp [next,set_bucket,same]
        simp [absent,same,untouched]
    · intro j
      change (sweep compare cut rest next).pending.get j = _
      rw [tailRemains]
      by_cases same : j=tag
      · subst j
        simp [fresh,next,set_bucket,remains]
      · simp [same,next,set_bucket]
    · change segment.tests+(sweep compare cut rest next).tests ≤
        (segment.arrived.map (tag, ·) ++ (sweep compare cut rest next).arrived).length+(tag::rest).length
      simp only [List.length_append,List.length_map,List.length_cons]
      omega

end TaggedCuts

section NativeResume

variable {t : Nat}

/-- A finite address for each native cut tag. For a fixed owning root,
every unaffected live receipt is either already admitted or stored at
its own adjusted raw key in the correct pending bucket. -/
structure CutMovement (ports : Ports A T) (before : RawRetirement.Bank T ℝ≥0)
    (oldCuts newCuts : A → Cut ℝ) (t : Nat) where
  tag : T → Fin t
  previous : Fin t → Cut ℝ
  current : Fin t → Cut ℝ
  moved : List (Fin t)
  pending : Vector (List (Timed T)) t
  distinct : moved.Nodup
  sorted : ∀ j, Sorted (pending.get j)
  before_cut : ∀ x, ports.ticketRoot x = ports.root → oldCuts (ports.ticket x) = previous (tag x)
  after_cut : ∀ x, ports.ticketRoot x = ports.root → newCuts (ports.ticket x) = current (tag x)
  monotone : ∀ j, (previous j).Included (current j)
  unchanged : ∀ j, j ∉ moved → previous j = current j
  stored : ∀ x z, ports.ticketRoot x = ports.root → before.done x = none → before.raw x = some z →
    ¬ (previous (tag x)).Admits (ports.adjust x z) → (x,ports.adjust x z) ∈ pending.get (tag x)

def CutMovement.release {ports : Ports A T} {before : RawRetirement.Bank T ℝ≥0} {oldCuts newCuts : A → Cut ℝ}
    (movement : CutMovement ports before oldCuts newCuts t) (compare : DecidableLE ℝ) : Sweep T t :=
  sweep compare movement.current movement.moved movement.pending

def dirty {ports : Ports A T} {before : RawRetirement.Bank T ℝ≥0} {oldCuts newCuts : A → Cut ℝ}
    (movement : CutMovement ports before oldCuts newCuts t) (compare : DecidableLE ℝ) (receipts : List T) : List T :=
  receipts ++ (movement.release compare).arrived.map (fun p => p.2.1)

omit [DecidableEq T] in
private theorem gate_eq {ports : Ports A T} {before : RawRetirement.Bank T ℝ≥0} {oldCuts newCuts : A → Cut ℝ}
    (movement : CutMovement ports before oldCuts newCuts t) (compare : DecidableLE ℝ) (receipts : List T)
    (oldFire newFire : Fire) (x : T) (z : ℝ≥0) (live : before.done x = none)
    (value : before.raw x = some z) (outside : x ∉ dirty movement compare receipts) :
    ClosedPhysicalRoot.gate ports oldCuts oldFire x z = true ↔
      ClosedPhysicalRoot.gate ports newCuts newFire x z = true := by
  unfold ClosedPhysicalRoot.gate
  simp only [decide_eq_true_eq]
  by_cases home : ports.ticketRoot x = ports.root
  · have beforeCut := movement.before_cut x home
    have afterCut := movement.after_cut x home
    simp only [home,lt_self_iff_false,false_or,true_and,beforeCut,afterCut]
    constructor
    · exact fun earlier => movement.monotone (movement.tag x) earlier
    · intro ready
      by_contra late
      have moved : movement.tag x ∈ movement.moved := by
        by_contra absent
        exact late (movement.unchanged _ absent ▸ ready)
      have earlier := movement.stored x z home live value late
      have admittedNow := (sweep_exact compare movement.current movement.moved movement.distinct
        movement.pending movement.sorted).1 (movement.tag x) (x,ports.adjust x z)
      have released : (movement.tag x,(x,ports.adjust x z)) ∈ (movement.release compare).arrived :=
        admittedNow.mpr ⟨moved,earlier,ready⟩
      exact outside (List.mem_append_right _ (List.mem_map.mpr ⟨_,released,rfl⟩))
  · simp [home]

omit [DecidableEq T] in
/-- The union of actually sent receipts and newly admitted prefixes is
sufficient for reusing the prior minimum tournament. -/
theorem eligible_untouched {addr : Addressing T n} {ports : Ports A T} {oldCuts newCuts : A → Cut ℝ}
    {initial delivered : Delivery T n} {reference : Body T × List Proposal}
    (sent : Delivery.Step addr initial delivered reference)
    (movement : CutMovement ports initial.physical.1.bank oldCuts newCuts t)
    (compare : DecidableLE ℝ) (oldFire newFire : Fire) (x : T)
    (outside : x ∉ dirty movement compare delivered.receipts) :
    RawRetirement.eligible initial.physical.1.bank
        (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩) x =
      RawRetirement.eligible (delivered.storage.view addr)
        (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts newFire⟩) x := by
  have unmodified : x ∉ delivered.receipts := fun hit => outside (List.mem_append_left _ hit)
  rw [show delivered.storage.view addr = delivered.physical.1.bank from sent.valid]
  unfold RawRetirement.eligible
  rw [sent.done,sent.raw x unmodified]
  cases live : initial.physical.1.bank.done x with
  | some retired => simp
  | none =>
    cases price : initial.physical.1.bank.raw x with
    | none => simp
    | some z =>
      have gate := gate_eq movement compare delivered.receipts oldFire newFire x z live price outside
      by_cases hit : ClosedPhysicalRoot.gate ports oldCuts oldFire x z = true
      · simp [RawRetirement.InCut,hit,gate.mp hit]
      · have later : ¬ ClosedPhysicalRoot.gate ports newCuts newFire x z = true := fun h => hit (gate.mpr h)
        simp [RawRetirement.InCut,hit,later]

/-- A concrete same-root resumed callback uses only prior receipt targets
and the changed cut buckets before restarting the cached passive minimum. -/
theorem resume_after_delivery {ports : Ports A T} {oldCuts newCuts : A → Cut ℝ}
    (addr : Addressing T n) (order : TicketOrder T) (rows : GraphRows g point)
    (ordered : order.entries.toList = rows.tickets)
    {initial delivered : Delivery T n} {reference : Body T × List Proposal}
    (sent : Delivery.Step addr initial delivered reference)
    (movement : CutMovement ports initial.physical.1.bank oldCuts newCuts t)
    (compare : DecidableLE ℝ) (oldFire newFire : Fire) (cursor : Cursor T ℝ≥0 n)
    (bank : cursor.store.view addr = initial.physical.1.bank)
    (valid : cursor.Valid addr order (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩)) :
    let result := IndexedPassiveRetirement.resume addr order rows (ClosedPhysicalRoot.gate ports newCuts) newFire
      delivered.physical.1 cursor delivered.storage (dirty movement compare delivered.receipts)
    result.1 = rows.passive (ClosedPhysicalRoot.gate ports newCuts) newFire delivered.physical.1 ∧
      result.2.Valid addr order (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts newFire⟩) := by
  apply IndexedPassiveRetirement.resume_exact addr order rows ordered _ _ _
    ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩ cursor valid _ sent.valid
  intro x absent
  rw [bank]
  exact eligible_untouched sent movement compare oldFire newFire x absent

end NativeResume


section StartingBuckets

variable {t : Nat}

/-- A pending key is stored in adjusted clock units, using the actual
raw value and the admission predicate of its own static address. -/
def pendingEntry (compare : DecidableLE ℝ) (ports : Ports A T) (bank : RawRetirement.Bank T ℝ≥0)
    (tag : T → Fin t) (previous : Fin t → Cut ℝ) (x : T) : Option (Timed T) :=
  match bank.done x, bank.raw x with
  | none, some z =>
    let price := ports.adjust x z
    if ports.ticketRoot x = ports.root ∧ admitted compare (previous (tag x)) price = false
      then some (x,price) else none
  | _, _ => none

private def before (compare : DecidableLE ℝ) (x y : Timed T) : Bool :=
  @decide _ (compare x.2 y.2)

omit [DecidableEq T] in
private theorem before_iff (compare : DecidableLE ℝ) (x y : Timed T) :
    before compare x y = true ↔ x.2 ≤ y.2 := by
  simp only [before,decide_eq_true_eq]

/-- At a cursor's start, assign live addresses to their static tag, then
sort each finite bucket by its actual adjusted raw key. -/
def prepare (compare : DecidableLE ℝ) (addr : Addressing T n) (ports : Ports A T)
    (bank : RawRetirement.Bank T ℝ≥0) (tag : T → Fin t) (previous : Fin t → Cut ℝ) :
    Vector (List (Timed T)) t :=
  let candidates := (List.finRange n).filterMap (fun i => pendingEntry compare ports bank tag previous (addr.decode i))
  let indexed := BusinessIndex.bucketed (fun p => some (tag p.1)) candidates
  Vector.ofFn (fun j => (indexed.get j).mergeSort (before compare))

omit [DecidableEq T] in
theorem prepare_sorted (compare : DecidableLE ℝ) (addr : Addressing T n) (ports : Ports A T)
    (bank : RawRetirement.Bank T ℝ≥0) (tag : T → Fin t) (previous : Fin t → Cut ℝ) (j : Fin t) :
    Sorted ((prepare compare addr ports bank tag previous).get j) := by
  rw [show (prepare compare addr ports bank tag previous).get j = _ from Vector.getElem_ofFn j.isLt]
  apply List.Pairwise.imp (fun h => (before_iff compare _ _).mp h)
  apply List.pairwise_mergeSort
  · intro x y z a b
    exact (before_iff compare _ _).mpr ((before_iff compare _ _).mp a |>.trans ((before_iff compare _ _).mp b))
  · intro x y
    rcases le_total x.2 y.2 with up | down
    · simp [(before_iff compare _ _).mpr up]
    · simp [(before_iff compare _ _).mpr down]

omit [DecidableEq T] in
theorem prepare_stored (compare : DecidableLE ℝ) (addr : Addressing T n) (ports : Ports A T)
    (bank : RawRetirement.Bank T ℝ≥0) (tag : T → Fin t) (previous : Fin t → Cut ℝ)
    (x : T) (z : ℝ≥0) (home : ports.ticketRoot x = ports.root) (live : bank.done x = none)
    (price : bank.raw x = some z) (later : ¬ (previous (tag x)).Admits (ports.adjust x z)) :
    (x,ports.adjust x z) ∈ (prepare compare addr ports bank tag previous).get (tag x) := by
  have no : admitted compare (previous (tag x)) (ports.adjust x z) = false :=
    Bool.eq_false_of_not_eq_true (fun hit => later ((admitted_iff compare _ _).mp hit))
  rw [show (prepare compare addr ports bank tag previous).get (tag x) = _ from Vector.getElem_ofFn (tag x).isLt,
    List.mem_mergeSort,BusinessIndex.bucketed_at]
  apply List.mem_filter.mpr
  refine ⟨List.mem_filterMap.mpr ⟨addr.slot x,List.mem_finRange _,?_⟩,decide_eq_true rfl⟩
  rw [addr.decode_slot]
  simp [pendingEntry,live,price,home,no]

end StartingBuckets

section SiteRanges

open MarkTree (Site)
open NativeCuts (Slice)

def leaves : MarkTree.Tree ℝ → Nat
  | .vertex _ => 1
  | .join left _ right => leaves left + leaves right

def ordinal : {tree : MarkTree.Tree ℝ} → Site tree → Nat
  | _, .vertex _ => 0
  | _, .left child => ordinal child
  | _, .right (l := left) child => leaves left + ordinal child

theorem ordinal_lt {tree : MarkTree.Tree ℝ} (site : Site tree) : ordinal site < leaves tree := by
  induction site with
  | vertex _ => exact Nat.zero_lt_one
  | left a ih => simp only [ordinal,leaves]; omega
  | right a ih => simp only [ordinal,leaves]; omega

def position {tree : MarkTree.Tree ℝ} (site : Site tree) : Fin (leaves tree) :=
  ⟨ordinal site,ordinal_lt site⟩

/-- Expand a contiguous address interval without inspecting the other
tag addresses of the job. -/
def rangeTags (t lower upper : Nat) (fits : upper ≤ t) : List (Fin t) :=
  (List.finRange (upper-lower)).map (fun j => ⟨lower+j.val,by have bound := j.isLt; omega⟩)

theorem mem_rangeTags {t lower upper : Nat} (fits : upper ≤ t) (j : Fin t) :
    j ∈ rangeTags t lower upper fits ↔ lower ≤ j.val ∧ j.val < upper := by
  constructor
  · intro found
    obtain ⟨i,_,eq⟩ := List.mem_map.mp found
    have pos := congrArg Fin.val eq
    have bound := i.isLt
    change lower+i.val = j.val at pos
    omega
  · rintro ⟨low,high⟩
    let i : Fin (upper-lower) := ⟨j.val-lower,by omega⟩
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,Fin.ext (by dsimp [i]; omega)⟩

theorem rangeTags_nodup {t lower upper : Nat} (fits : upper ≤ t) :
    (rangeTags t lower upper fits).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_finRange _)
  intro x _ y _ eq
  have val := congrArg Fin.val eq
  apply Fin.ext
  change lower+x.val = lower+y.val at val
  omega

/-- Two callbacks in a single left visit can affect only the contiguous
left range. The unchanged right side still sees the same open cut. -/
theorem left_local {left right : MarkTree.Tree ℝ} (slice : Slice ℝ) (old new : Site left → Cut ℝ)
    (site : Site (.join left slice.width right))
    (outside : position site ∉ rangeTags (leaves (.join left slice.width right)) 0 (leaves left)
      (Nat.le_add_right _ _)) :
    PhysicalBusiness.leftView slice old site = PhysicalBusiness.leftView slice new site := by
  cases site with
  | left child =>
    exact False.elim (outside ((mem_rangeTags _ _).mpr ⟨Nat.zero_le _,ordinal_lt child⟩))
  | right child => rfl

/-- Two callbacks in a single right visit can affect only the right
range. Every left ticket keeps the same tagged end cut. -/
theorem right_local {left right : MarkTree.Tree ℝ} (slice : Slice ℝ) (old new : Site right → Cut ℝ)
    (site : Site (.join left slice.width right))
    (outside : position site ∉ rangeTags (leaves (.join left slice.width right)) (leaves left)
      (leaves (.join left slice.width right)) le_rfl) :
    PhysicalBusiness.rightView slice old site = PhysicalBusiness.rightView slice new site := by
  cases site with
  | left child => rfl
  | right child =>
    exact False.elim (outside ((mem_rangeTags _ _).mpr
      ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (ordinal_lt child) _⟩))

end SiteRanges


section Callback

variable {t : Nat}

structure Continuation (A T : Type*) (n t : Nat) where
  book : Book A T
  offers : List (WindowExhaustion.Offer A)
  cursor : Cursor T ℝ≥0 n
  delivery : Delivery T n
  cutAdvance : Sweep T t

/-- The continued callback executes one cut sweep, one passive closure,
and one dispatch of the selected business buckets. It retains the
updated raw array, receipt addresses, and unadmitted bucket suffixes. -/
def continueWork {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (addr : Addressing T n) (order : TicketOrder T) (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    {before : RawRetirement.Bank T ℝ≥0} {oldCuts newCuts : A → Cut ℝ}
    (movement : CutMovement ports before oldCuts newCuts t) (compare : DecidableLE ℝ)
    (incoming : Delivery T n) (cursor : Cursor T ℝ≥0 n) (site : A) (key : ℝ)
    (book : Book A T) : Continuation A T n t :=
  let fire := ClosedPhysicalRoot.event ports site key book.next
  let cuts := movement.release compare
  let changed := incoming.receipts ++ cuts.arrived.map (fun p => p.2.1)
  let next := IndexedPassiveRetirement.resume addr order rows (ClosedPhysicalRoot.gate ports newCuts) fire
    book.physical cursor incoming.storage changed
  let snapshot := next.1
  let result := deliver addr dispatch site fire snapshot (fun y => newCuts (ports.destination y)) next.2.store
  let log := result.physical.2.map (ScalarExecution.Proposal.written fire)
  let reduced := result.physical.2.filter (fun q => q.target.root == ports.root)
  ⟨⟨result.physical.1,book.next+1,(site,fire)::book.events,log++book.offers,(fire,snapshot)::book.samples⟩,
    reduced.map (fun q => ⟨ports.destination q.target,q.scalar,q.frontier.endpoint⟩),
    next.2,result,cuts⟩

theorem continueWork_exact {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (addr : Addressing T n) (order : TicketOrder T) (dispatch : IndexedNativeCalendar.Dispatch ports rows a r)
    (ordered : order.entries.toList = rows.tickets) {oldCuts newCuts : A → Cut ℝ}
    {initial incoming : Delivery T n} {reference : Body T × List Proposal}
    (sent : Delivery.Step addr initial incoming reference)
    (movement : CutMovement ports initial.physical.1.bank oldCuts newCuts t) (compare : DecidableLE ℝ)
    (oldFire : Fire) (cursor : Cursor T ℝ≥0 n) (atCursor : cursor.store.view addr = initial.physical.1.bank)
    (valid : cursor.Valid addr order (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports oldCuts oldFire⟩))
    (site : A) (key : ℝ) (book : Book A T) (incomingBook : incoming.physical.1 = book.physical) :
    let result := continueWork addr order dispatch movement compare incoming cursor site key book
    let fire := ClosedPhysicalRoot.event ports site key book.next
    let snapshot := rows.passive (ClosedPhysicalRoot.gate ports newCuts) fire book.physical
    (result.book,result.offers) = ClosedPhysicalRoot.work ports rows newCuts site key book ∧
      result.cursor.store.view addr = snapshot.bank ∧
      Delivery.Step addr ⟨(snapshot,[]),result.cursor.store,[]⟩ result.delivery
        (rows.deliver fire (fun y => newCuts (ports.destination y)) snapshot) ∧
      result.cursor.Valid addr order (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts fire⟩) := by
  let fire := ClosedPhysicalRoot.event ports site key book.next
  let resume := IndexedPassiveRetirement.resume addr order rows (ClosedPhysicalRoot.gate ports newCuts) fire
    book.physical cursor incoming.storage (dirty movement compare incoming.receipts)
  have closure := resume_after_delivery addr order rows ordered sent movement compare oldFire fire cursor atCursor valid
  rw [incomingBook] at closure
  change resume.1 = rows.passive (ClosedPhysicalRoot.gate ports newCuts) fire book.physical ∧
    resume.2.Valid addr order (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports newCuts fire⟩) at closure
  have output := deliver_exact addr dispatch site key book.next resume.1
    (fun y => newCuts (ports.destination y)) resume.2.store rfl
  let result := deliver addr dispatch site fire resume.1 (fun y => newCuts (ports.destination y)) resume.2.store
  have same : result.physical =
      rows.deliver fire (fun y => newCuts (ports.destination y)) resume.1 := output.physical
  refine ⟨?_,?_,?_,closure.2⟩
  · unfold continueWork ClosedPhysicalRoot.work
    change ((⟨result.physical.1,book.next+1,(site,fire)::book.events,
        result.physical.2.map (ScalarExecution.Proposal.written fire) ++ book.offers,(fire,resume.1)::book.samples⟩ : Book A T),
      (result.physical.2.filter (fun q => q.target.root == ports.root)).map
        (fun q => (⟨ports.destination q.target,q.scalar,q.frontier.endpoint⟩ : WindowExhaustion.Offer A))) = _
    rw [same,closure.1]
  · change resume.2.store.view addr = (rows.passive (ClosedPhysicalRoot.gate ports newCuts) fire book.physical).bank
    rw [← closure.1]
    rfl
  · let exactSnapshot := rows.passive (ClosedPhysicalRoot.gate ports newCuts) fire book.physical
    change Delivery.Step addr ⟨(exactSnapshot,[]),resume.2.store,[]⟩ result
      (rows.deliver fire (fun y => newCuts (ports.destination y)) exactSnapshot)
    rw [show exactSnapshot = resume.1 from closure.1.symm]
    exact output

end Callback

end UndirectedSSSP.NativePassiveDeltas
