import GraphForest
import Mathlib.Data.List.Sort
import Std.Data.TreeMap.Lemmas

/-! Stable direct-address registration of physical writer batches. Direct and
terminal writers use physical addresses. Ready writers use the first-group
signal, whose address is independent of the physical address of the callback. -/
noncomputable section

namespace UndirectedSSSP.BusinessIndex

open scoped NNReal
open ProxyCalendar (Fire)
open PhysicalBusiness (Batch Body Donor GraphRows)
open NativeCuts (Cut)
open OriginalOutput (Graph)
attribute [local instance] lexOrd

variable {T V Id : Type*} {g : Graph V ℝ≥0 Id} {point : T → V}

/-- Insert one registered occurrence. Duplicate physical rows in different
occurrences retain their distinct registration positions. -/
def push {E : Type*} {n : Nat} (key : E → Option (Fin n))
    (e : E) (rows : Vector (List E) n) : Vector (List E) n :=
  match key e with
  | none => rows
  | some k => rows.set k.val (e :: rows.get k) k.isLt

/-- Fill a dense direct-address table, visiting each input registration once.
Consing from the right retains the original order in every bucket. -/
def bucketed {E : Type*} {n : Nat} (key : E → Option (Fin n)) (items : List E) :
    Vector (List E) n :=
  items.foldr (push key) (Vector.replicate n [])

private theorem push_get {E : Type*} {n : Nat} (key : E → Option (Fin n)) (e : E)
    (rows : Vector (List E) n) (slot : Fin n) :
    (push key e rows).get slot = if key e=some slot then e::rows.get slot else rows.get slot := by
  unfold push
  cases encoded : key e with
  | none => simp
  | some j =>
    by_cases same : j=slot
    · subst j
      simp only [ite_true]
      exact Vector.getElem_set_self _
    · simp only [Option.some.injEq, ite_eq_right same]
      exact Vector.getElem_set_ne j.isLt slot.isLt (fun h => same (Fin.ext h))

theorem bucketed_at {E : Type*} {n : Nat} (key : E → Option (Fin n)) (items : List E) (slot : Fin n) :
    (bucketed key items).get slot = items.filter (fun e => decide (key e=some slot)) := by
  induction items with
  | nil => exact Vector.getElem_replicate slot.isLt
  | cons e es ih =>
    change (push key e (bucketed key es)).get slot = _
    rw [push_get, ih]
    simp only [List.filter_cons, decide_eq_true_eq]

abbrev Entry (g : Graph V ℝ≥0 Id) (point : T → V) := Batch g point × Nat

def address : Donor → Option Nat
  | .direct x | .terminal x => some x
  | .ready .. => none

def addressIndex (n : Nat) (b : Batch g point) : Option (Fin n) :=
  (address b.donor).bind (fun x => if h : x<n then some ⟨x,h⟩ else none)

theorem addressIndex_exact {n : Nat} {b : Batch g point} {i : Fin n} :
    addressIndex n b = some i ↔ address b.donor = some i.val := by
  unfold addressIndex
  cases got : address b.donor with
  | none => simp
  | some x =>
    simp only [Option.bind_some, Option.some.injEq]
    split <;> rename_i h
    · constructor
      · intro equal
        exact congrArg Fin.val (Option.some.inj equal)
      · intro equal
        exact congrArg some (Fin.ext equal)
    · simp only [reduceCtorEq, false_iff]
      intro eq
      exact h (eq ▸ i.isLt)

abbrev Signal := Nat × Nat × Nat

def signal : Donor → Option Signal
  | .ready _ root body place => some (root,body,place)
  | .direct _ | .terminal _ => none

def fireSignal (c : Fire) : Option Signal :=
  if c.kind=.firstGroup then some (c.root,c.body,c.container) else none

/-- This numbering may be the compiler's existing index of registered ready
groups. Unregistered signals can use `none`. -/
structure ReadyNumbering (n : Nat) where
  number : Signal → Option (Fin n)
  faithful : ∀ {a b i}, number a=some i → number b=some i → a=b

def readyIndex {n : Nat} (r : ReadyNumbering n) (b : Batch g point) : Option (Fin n) :=
  (signal b.donor).bind r.number

def addressed (c : Fire) (b : Batch g point) : Bool :=
  decide (address b.donor=some c.address)

def signaled (c : Fire) (b : Batch g point) : Bool :=
  match fireSignal c with
  | none => false
  | some q => decide (signal b.donor=some q)

theorem distinct_lanes (c : Fire) (b : Batch g point) : addressed c b = true → signaled c b = false := by
  cases h : b.donor <;> simp [addressed,signaled,address,signal,h]
  all_goals split <;> simp

private theorem ordered_indices {E : Type*} (xs : List E) (start : Nat) :
    (xs.zipIdx start).Pairwise (fun a b => a.2<b.2) := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih _⟩
    intro row present
    exact (Nat.lt_succ_self start).trans_le (List.le_snd_of_mem_zipIdx present)

private def before {E : Type*} (a b : E × Nat) : Bool := decide (a.2≤b.2)

private theorem merge_lanes {E : Type*} (xs : List (E × Nat)) (a b : E × Nat → Bool)
    (ord : xs.Pairwise (fun x y => x.2<y.2)) (apart : ∀ x, a x = true → b x = false) :
    (xs.filter a).merge (xs.filter b) before = xs.filter (fun x => a x || b x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp ord
    have sorted := ih tail
    by_cases left : a x=true
    · have right := apart x left
      simp only [List.filter_cons,left,right,Bool.true_or,Bool.false_eq_true,ite_true,ite_false]
      cases h : xs.filter b with
      | nil =>
        rw [List.merge_right]
        rw [h,List.merge_right] at sorted
        exact congrArg (List.cons x) sorted
      | cons y ys =>
        have member : y∈xs := List.mem_of_mem_filter (h ▸ List.mem_cons_self)
        have compare : before x y = true := decide_eq_true ((earlier y member).le)
        rw [List.cons_merge_cons_pos _ _ _ compare, ← h, sorted]
    · by_cases right : b x=true
      · have no : a x=false := Bool.eq_false_of_not_eq_true left
        simp only [List.filter_cons,no,right,Bool.false_or,Bool.false_eq_true,ite_false,ite_true]
        cases h : xs.filter a with
        | nil =>
          rw [List.nil_merge]
          rw [h,List.nil_merge] at sorted
          exact congrArg (List.cons x) sorted
        | cons y ys =>
          have member : y∈xs := List.mem_of_mem_filter (h ▸ List.mem_cons_self)
          have compare : ¬ before y x = true := fun cmp =>
            Nat.not_le_of_gt (earlier y member) (of_decide_eq_true cmp)
          rw [List.cons_merge_cons_neg _ _ _ compare, ← h, sorted]
      · have noA : a x=false := Bool.eq_false_of_not_eq_true left
        have noB : b x=false := Bool.eq_false_of_not_eq_true right
        simpa only [List.filter_cons,noA,noB,Bool.false_or,Bool.false_eq_true,ite_false] using sorted

structure Table (g : Graph V ℝ≥0 Id) (point : T → V) (addresses readySlots : Nat) where
  physical : Vector (List (Entry g point)) addresses
  ready : Vector (List (Entry g point)) readySlots

def build (addresses : Nat) {r : Nat} (ready : ReadyNumbering r) (writers : List (Batch g point)) :
    Table g point addresses r :=
  let numbered := writers.zipIdx
  ⟨bucketed (fun w => addressIndex addresses w.1) numbered,
   bucketed (fun w => readyIndex ready w.1) numbered⟩

def physicalAt {a r : Nat} (table : Table g point a r) (c : Fire) : List (Entry g point) :=
  if h : c.address<a then table.physical.get ⟨c.address,h⟩ else []

def readyAt {a r : Nat} (table : Table g point a r) (ready : ReadyNumbering r) (c : Fire) :
    List (Entry g point) :=
  match (fireSignal c).bind ready.number with
  | none => []
  | some key => table.ready.get key

def select {a r : Nat} (table : Table g point a r) (ready : ReadyNumbering r) (c : Fire) :
    List (Entry g point) :=
  (physicalAt table c).merge (readyAt table ready c) before

theorem physical_at {a r : Nat} (ready : ReadyNumbering r) (writers : List (Batch g point))
    (c : Fire) (within : c.address<a) :
    physicalAt (build a ready writers) c = writers.zipIdx.filter (fun w => addressed c w.1) := by
  simp only [physicalAt, within, dite_true, build, bucketed_at]
  apply List.filter_congr
  intro w _
  simp [addressed, addressIndex_exact]

def ReadyCoverage {r : Nat} (ready : ReadyNumbering r) (writers : List (Batch g point)) :=
  ∀ w∈writers, ∀ q, signal w.donor=some q → (ready.number q).isSome

private def readyRegistrations (writers : List (Batch g point)) : List (Signal × Fin writers.length) :=
  writers.zipIdx.attach.filterMap fun w =>
    (signal w.1.1.donor).map fun q => (q,⟨w.1.2,List.snd_lt_of_mem_zipIdx w.2⟩)

private theorem registration_key {writers : List (Batch g point)} {q : Signal} {i : Fin writers.length}
    (registered : (q,i) ∈ readyRegistrations writers) :
    signal (writers.get i).donor = some q := by
  obtain ⟨w,_,got⟩ := List.mem_filterMap.mp registered
  obtain ⟨⟨b,j⟩,hj⟩ := w
  have h := List.fst_eq_of_mem_zipIdx hj
  change (signal b.donor).map (fun q => (q,⟨j,List.snd_lt_of_mem_zipIdx hj⟩)) = some (q,i) at got
  cases eq : signal b.donor with
  | none => simp [eq] at got
  | some key =>
    have pair : (key,⟨j,List.snd_lt_of_mem_zipIdx hj⟩) = (q,i) := by simpa [eq] using got
    have sameIdx : (⟨j,List.snd_lt_of_mem_zipIdx hj⟩ : Fin writers.length) = i := congrArg Prod.snd pair
    have read : b = writers.get ⟨j,List.snd_lt_of_mem_zipIdx hj⟩ := by simpa using h
    rw [← sameIdx, ← read]
    exact eq.trans (congrArg some (congrArg Prod.fst pair))

private theorem registration_for {writers : List (Batch g point)} {w : Batch g point} (found : w∈writers)
    {q : Signal} (registered : signal w.donor=some q) : ∃ i, (q,i) ∈ readyRegistrations writers := by
  have seen : w ∈ (writers.zipIdx).map Prod.fst := by rw [List.zipIdx_map_fst]; exact found
  obtain ⟨⟨b,k⟩,present,rfl⟩ := List.mem_map.mp seen
  refine ⟨⟨k,List.snd_lt_of_mem_zipIdx present⟩, List.mem_filterMap.mpr ?_⟩
  refine ⟨⟨(b,k),present⟩, List.mem_attach _ _, ?_⟩
  simp [registered]

private def keyTable {r : Nat} (registrations : List (Signal × Fin r)) : Std.TreeMap Signal (Fin r) :=
  registrations.foldr (fun p table => table.insert p.1 p.2) ∅

private theorem key_table_origin {r : Nat} (registrations : List (Signal × Fin r)) {q : Signal} {i : Fin r}
    (found : (keyTable registrations)[q]? = some i) : (q,i) ∈ registrations := by
  induction registrations with
  | nil => simp [keyTable] at found
  | cons first tail ih =>
    obtain ⟨key,val⟩ := first
    change ((keyTable tail).insert key val)[q]? = some i at found
    rw [Std.TreeMap.getElem?_insert] at found
    by_cases h : key=q
    · subst key
      have eq : val=i := by simpa using found
      subst val
      exact List.mem_cons_self
    · have diff : compare key q ≠ .eq := fun same => h (Std.LawfulEqCmp.eq_of_compare same)
      exact List.mem_cons_of_mem _ (ih (by simpa only [ite_eq_right diff] using found))

private theorem key_table_hit {r : Nat} (registrations : List (Signal × Fin r)) {q : Signal} {i : Fin r}
    (found : (q,i) ∈ registrations) : ((keyTable registrations)[q]?).isSome := by
  induction registrations with
  | nil => cases found
  | cons first tail ih =>
    obtain ⟨key,val⟩ := first
    change (((keyTable tail).insert key val)[q]?).isSome
    by_cases h : key=q
    · subst key
      simp
    · have diff : compare key q ≠ .eq := fun same => h (Std.LawfulEqCmp.eq_of_compare same)
      rw [Std.TreeMap.getElem?_insert,ite_eq_right diff]
      apply ih
      rcases List.mem_cons.mp found with eq | previous
      · exact (h (congrArg Prod.fst eq.symm)).elim
      · exact previous

/-- Build the ready-signal directory once from the actual registrations. A
shared signal uses the position of its first writer as a dense array address.
A query is a lookup in the sparse directory, independent of other buckets. -/
def numberReady (writers : List (Batch g point)) : ReadyNumbering writers.length := by
  let table := keyTable (readyRegistrations writers)
  refine ⟨fun q => table[q]?, ?_⟩
  intro a b i first second
  exact Option.some.inj ((registration_key (key_table_origin (readyRegistrations writers) first)).symm.trans
    (registration_key (key_table_origin (readyRegistrations writers) second)))

theorem numbered_ready_coverage (writers : List (Batch g point)) : ReadyCoverage (numberReady writers) writers := by
  intro w hw q hq
  obtain ⟨i,hi⟩ := registration_for hw hq
  exact key_table_hit (readyRegistrations writers) hi

theorem ready_at {a r : Nat} (ready : ReadyNumbering r) (writers : List (Batch g point))
    (coverage : ReadyCoverage ready writers) (c : Fire) :
    readyAt (build a ready writers) ready c = writers.zipIdx.filter (fun w => signaled c w.1) := by
  unfold readyAt signaled
  cases fired : fireSignal c with
  | none => simp
  | some group =>
    cases known : ready.number group with
    | none =>
      simp only [Option.bind_some,known]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro e he impossible
      have sameGroup := of_decide_eq_true impossible
      have covered := coverage e.1 (List.fst_mem_of_mem_zipIdx he) group sameGroup
      simp [known] at covered
    | some slot =>
      simp only [Option.bind_some,known,build,bucketed_at]
      apply List.filter_congr
      intro e _
      have found : ((signal e.1.donor).bind ready.number = some slot) ↔ signal e.1.donor = some group := by
        cases entry : signal e.1.donor with
        | none => simp
        | some g =>
          simp only [Option.bind_some, Option.some.injEq]
          constructor
          · intro got
            exact ready.faithful got known
          · intro eq
            simpa [eq] using known
      simp only [readyIndex,found]

theorem selected_order {a r : Nat} (ready : ReadyNumbering r) (writers : List (Batch g point))
    (coverage : ReadyCoverage ready writers) (c : Fire) (within : c.address<a) :
    select (build a ready writers) ready c =
      writers.zipIdx.filter (fun w => addressed c w.1 || signaled c w.1) := by
  unfold select
  rw [physical_at ready writers c within, ready_at ready writers coverage c]
  exact merge_lanes _ _ _ (ordered_indices writers 0) (fun e => distinct_lanes c e.1)

/-- Merge the two already ordered buckets and count the pairs of heads
examined. The unopposed tail is reused. -/
def mergeCounted {E : Type*} : List (E × Nat) → List (E × Nat) → List (E × Nat) × Nat
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs, y::ys =>
    if before x y then
      let rest := mergeCounted xs (y::ys)
      (x::rest.1,rest.2+1)
    else
      let rest := mergeCounted (x::xs) ys
      (y::rest.1,rest.2+1)
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp_wf

theorem merge_counted_order {E : Type*} (xs ys : List (E × Nat)) :
    (mergeCounted xs ys).1 = xs.merge ys before := by
  cases xs with
  | nil => simp [mergeCounted]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeCounted]
    | cons y ys =>
      by_cases ordered : before x y = true
      · simp [mergeCounted,ordered,merge_counted_order xs (y::ys)]
      · simp [mergeCounted,ordered,merge_counted_order (x::xs) ys]
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf

theorem merge_counted_bound {E : Type*} (xs ys : List (E × Nat)) :
    (mergeCounted xs ys).2 ≤ xs.length + ys.length := by
  cases xs with
  | nil => simp [mergeCounted]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeCounted]
    | cons y ys =>
      by_cases ordered : before x y = true
      · have rest := merge_counted_bound xs (y::ys)
        simp only [List.length_cons] at rest
        simp [mergeCounted,ordered]
        omega
      · have rest := merge_counted_bound (x::xs) ys
        simp only [List.length_cons] at rest
        simp [mergeCounted,ordered]
        omega
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf

def relevant (c : Fire) (b : Batch g point) : Bool := addressed c b || signaled c b

theorem source_missed (c : Fire) (b : Batch g point) (snapshot running : Body T)
    (miss : relevant c b = false) : PhysicalBusiness.source b c snapshot running = none := by
  cases donor : b.donor with
  | direct addr =>
    have outside : c.address≠addr := by
      intro eq
      simp [relevant,addressed,address,donor,eq] at miss
    simp [PhysicalBusiness.source,donor,outside]
  | terminal addr =>
    have outside : c.address≠addr := by
      intro eq
      simp [relevant,addressed,address,donor,eq] at miss
    simp [PhysicalBusiness.source,donor,outside]
  | ready item root body place =>
    have outside : ¬(c.kind=.firstGroup ∧ c.root=root ∧ c.body=body ∧ c.container=place) := by
      intro hit
      simp [relevant,signaled,fireSignal,signal,donor,hit.1,hit.2.1,hit.2.2.1,hit.2.2.2] at miss
    have rejected : ¬(c.kind=.firstGroup ∧ c.root=root ∧ c.body=body ∧ c.container=place ∧ item ∉ running.spent) :=
      fun selected => outside ⟨selected.1,selected.2.1,selected.2.2.1,selected.2.2.2.1⟩
    simp [PhysicalBusiness.source,donor,rejected]

private theorem selected_batches (writers : List (Batch g point)) (c : Fire) (start : Nat) :
    ((writers.zipIdx start).filter (fun w => relevant c w.1)).map Prod.fst = writers.filter (relevant c) := by
  induction writers generalizing start with
  | nil => rfl
  | cons head tail ih =>
    cases hit : relevant c head <;> simp [List.zipIdx_cons,hit,ih]

section Delivery
variable [DecidableEq T]

abbrev Accumulator (T : Type*) := Body T × List ScalarExecution.Proposal

private theorem filtered_delivery (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ)
    (writers : List (Batch g point)) (acc : Accumulator T) :
    (writers.filter (relevant c)).foldl (PhysicalBusiness.send c snapshot front) acc =
      writers.foldl (PhysicalBusiness.send c snapshot front) acc := by
  induction writers generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    cases hit : relevant c b with
    | true => simp [hit,ih]
    | false =>
      have skipped : PhysicalBusiness.send c snapshot front acc b = acc := by
        simp only [PhysicalBusiness.send, source_missed c b snapshot acc.1 hit]
      simp [hit,ih,skipped]

/-- Evaluate only the batches from the callback's two buckets. A ready batch
still reads the evolving spent set in its original position. -/
def deliver {a r : Nat} (table : Table g point a r) (ready : ReadyNumbering r)
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) : Accumulator T :=
  (select table ready c).foldl (fun acc w => PhysicalBusiness.send c snapshot front acc w.1) (snapshot,[])

/-- Exact physical bank, ordered scalar proposals, and shared spent set for
the indexed business pass. -/
theorem deliver_same {a r : Nat} (ready : ReadyNumbering r) (rows : GraphRows g point)
    (coverage : ReadyCoverage ready rows.batches) (c : Fire) (within : c.address<a)
    (snapshot : Body T) (front : Fire → Cut ℝ) :
    deliver (build a ready rows.batches) ready c snapshot front = rows.deliver c front snapshot := by
  unfold deliver PhysicalBusiness.GraphRows.deliver
  rw [selected_order ready rows.batches coverage c within]
  change (rows.batches.zipIdx.filter (fun w => relevant c w.1)).foldl
    (fun acc w => PhysicalBusiness.send c snapshot front acc w.1) (snapshot,[]) = _
  rw [← List.foldl_map, selected_batches]
  exact filtered_delivery c snapshot front _ _

structure Visits where
  tableReads : Nat
  ordinalComparisons : Nat
  writerChecks : Nat

/-- Count direct bucket reads, ordinal comparisons and writer-source checks
in the indexed callback. Obtaining the ready group number, the internal
spent-set check, and the rows of a selected writer have their own costs. -/
def deliverMeasured {a r : Nat} (table : Table g point a r) (ready : ReadyNumbering r)
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) : Accumulator T × Visits :=
  let selected := mergeCounted (physicalAt table c) (readyAt table ready c)
  let read := (if c.address<a then 1 else 0) + ((fireSignal c).bind ready.number).isSome.toNat
  let acc := selected.1.foldl (fun s w => PhysicalBusiness.send c snapshot front s w.1) (snapshot,[])
  (acc,⟨read,selected.2,selected.1.length⟩)

theorem measured_same {a r : Nat} (table : Table g point a r) (ready : ReadyNumbering r)
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) :
    (deliverMeasured table ready c snapshot front).1 = deliver table ready c snapshot front := by
  simp only [deliverMeasured,deliver,select,merge_counted_order]

/-- No unselected address bucket is scanned. The sum of the two actual
bucket sizes pays both writer-source checks and comparisons in the merge. -/
theorem measured_bucket_work {a r : Nat} (table : Table g point a r) (ready : ReadyNumbering r)
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) :
    let visited := (deliverMeasured table ready c snapshot front).2
    let selected := (physicalAt table c).length + (readyAt table ready c).length
    visited.tableReads ≤ 2 ∧ visited.writerChecks = selected ∧ visited.ordinalComparisons ≤ selected := by
  dsimp only [deliverMeasured]
  refine ⟨?_,?_,merge_counted_bound _ _⟩
  · have reach : (if c.address<a then 1 else 0)≤1 := by split <;> decide
    have optional : ((fireSignal c).bind ready.number).isSome.toNat≤1 := by
      cases (fireSignal c).bind ready.number <;> simp
    omega
  · rw [merge_counted_order, List.length_merge]

/-- The complete closed-root callback with the dense writer table installed
at its business phase. Its passive phase and chronology use the original
callback's state and cut function. -/
def workIndexed {A : Type*} {n r : Nat} (ports : ClosedPhysicalRoot.Ports A T) (rows : GraphRows g point)
    (table : Table g point n r) (ready : ReadyNumbering r) (cuts : A → Cut ℝ)
    (site : A) (key : ℝ) (book : ClosedPhysicalRoot.Book A T) :
    ClosedPhysicalRoot.Book A T × List (WindowExhaustion.Offer A) :=
  let c := ClosedPhysicalRoot.event ports site key book.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate ports cuts) c book.physical
  let res := deliver table ready c snapshot (fun y => cuts (ports.destination y))
  let log := res.2.map (ScalarExecution.Proposal.written c)
  let localRows := res.2.filter (fun q => q.target.root == ports.root)
  (⟨res.1,book.next+1,(site,c)::book.events,log++book.offers,(c,snapshot)::book.samples⟩,
   localRows.map (fun q => ⟨ports.destination q.target,q.scalar,q.frontier.endpoint⟩))

theorem work_indexed_same {A : Type*} {n r : Nat} (ports : ClosedPhysicalRoot.Ports A T)
    (rows : GraphRows g point) (ready : ReadyNumbering r) (coverage : ReadyCoverage ready rows.batches)
    (cuts : A → Cut ℝ) (site : A) (within : (ports.template site).address<n) (key : ℝ)
    (book : ClosedPhysicalRoot.Book A T) :
    workIndexed ports rows (build n ready rows.batches) ready cuts site key book =
      ClosedPhysicalRoot.work ports rows cuts site key book := by
  have valid : (ClosedPhysicalRoot.event ports site key book.next).address<n := within
  simp only [workIndexed, ClosedPhysicalRoot.work, deliver_same ready rows coverage _ valid]

section Execution
open WindowExhaustion (Machine Sites Sweep)
open ClosedPhysicalRoot (Book Ports lower)
variable {A : Type*} [DecidableEq A] {n r : Nat}

/-- Execute the actual native sweep with one shared writer table. The same
two buckets are loaded only when a corresponding callback fires. -/
def executeIndexed (ports : Ports A T) (rows : GraphRows g point) (table : Table g point n r)
    (ready : ReadyNumbering r) :
    {sites : Sites A} → {lo hi : ℝ} → {closed : Bool} → Sweep A sites lo hi closed →
    ((A → Cut ℝ) → (A → Cut ℝ)) → Machine A (Book A T) → Machine A (Book A T)
  | _, lo, hi, closed, .leaf site .., lift, m =>
    WindowExhaustion.probe (workIndexed ports rows table ready (lift (fun _ => ⟨hi,closed⟩))) ⟨site,lo,hi,closed⟩ m
  | .children ls rs, lo, hi, closed, .children l q, lift, m => by
    classical
    let left := executeIndexed ports rows table ready l (fun sub => lift (fun a => if ls.Owns a then sub a else lower lo)) m
    exact executeIndexed ports rows table ready q (fun sub => lift (fun a => if rs.Owns a then sub a else ⟨hi,closed⟩)) left
  | _, _, _, _, .cut l q, lift, m =>
    executeIndexed ports rows table ready q lift (executeIndexed ports rows table ready l lift m)

theorem execute_indexed_same (ports : Ports A T) (rows : GraphRows g point)
    (ready : ReadyNumbering r) (coverage : ReadyCoverage ready rows.batches)
    (within : ∀ site, (ports.template site).address<n)
    {sites : Sites A} {lo hi : ℝ} {closed : Bool} (plan : Sweep A sites lo hi closed)
    (lift : (A → Cut ℝ) → (A → Cut ℝ)) (m : Machine A (Book A T)) :
    executeIndexed ports rows (build n ready rows.batches) ready plan lift m =
      ClosedPhysicalRoot.execute ports rows plan lift m := by
  have same (cuts : A → Cut ℝ) :
      workIndexed ports rows (build n ready rows.batches) ready cuts = ClosedPhysicalRoot.work ports rows cuts := by
    funext site key book
    exact work_indexed_same ports rows ready coverage cuts site (within site) key book
  induction plan generalizing lift m with
  | leaf => simp only [executeIndexed, ClosedPhysicalRoot.execute, same]
  | children l q il iq => simp only [executeIndexed, ClosedPhysicalRoot.execute, il, iq]
  | @cut sites lo mid hi closed l q il iq =>
    cases sites <;> simp only [executeIndexed, ClosedPhysicalRoot.execute, il, iq]

def runRootIndexed (rows : GraphRows g point) (table : Table g point n r) (ready : ReadyNumbering r)
    (root : GraphForest.Root A T) (book : Book A T) : Book A T :=
  let m : Machine A (Book A T) := ⟨book,root.initialKey book,fun _ => root.opening book,fun _ => false⟩
  let plan := WindowExhaustion.grid root.sites root.width (root.cap book) root.positive
    (WindowExhaustion.scanAll root.sites) (root.capacity book) (root.opening book) (root.enough book)
  (executeIndexed root.ports rows table ready plan id m).body

/-- The table is compiled once outside the forest and reused by all roots. -/
def runForestIndexed (rows : GraphRows g point) (table : Table g point n r) (ready : ReadyNumbering r)
    (seeds : List Nat) : List (GraphForest.Root A T) → Book A T → Book A T
  | [], b => b
  | j::rest,b => if GraphForest.rootEnabled seeds b j.ports.root then
      runForestIndexed rows table ready seeds rest (runRootIndexed rows table ready j b)
    else runForestIndexed rows table ready seeds rest b

theorem forest_indexed_same (rows : GraphRows g point) (ready : ReadyNumbering r)
    (coverage : ReadyCoverage ready rows.batches) (seeds : List Nat) (roots : List (GraphForest.Root A T))
    (within : ∀ j∈roots, ∀ site, (j.ports.template site).address<n) (book : Book A T) :
    runForestIndexed rows (build n ready rows.batches) ready seeds roots book =
      GraphForest.run rows seeds roots book := by
  induction roots generalizing book with
  | nil => rfl
  | cons root tail ih =>
    have run : runRootIndexed rows (build n ready rows.batches) ready root book = root.run rows book := by
      simp only [runRootIndexed,GraphForest.Root.run,
        execute_indexed_same root.ports rows ready coverage (within root List.mem_cons_self)]
    have rest := ih (fun j hj => within j (List.mem_cons_of_mem _ hj))
    simp [runForestIndexed,GraphForest.run,run,rest]

/-- Derive both tables from the original registrations and execute the forest
with their shared directory. Only the native address capacity is supplied. -/
def runCompiled (rows : GraphRows g point) (addresses : Nat) (seeds : List Nat)
    (roots : List (GraphForest.Root A T)) (book : Book A T) : Book A T :=
  let ready := numberReady rows.batches
  let table := build addresses ready rows.batches
  runForestIndexed rows table ready seeds roots book

theorem compiled_forest_same (rows : GraphRows g point) (addresses : Nat) (seeds : List Nat)
    (roots : List (GraphForest.Root A T)) (within : ∀ j∈roots, ∀ site, (j.ports.template site).address<addresses)
    (book : Book A T) :
    runCompiled rows addresses seeds roots book = GraphForest.run rows seeds roots book :=
  forest_indexed_same rows (numberReady rows.batches) (numbered_ready_coverage rows.batches) seeds roots within book

end Execution
end Delivery

end UndirectedSSSP.BusinessIndex
