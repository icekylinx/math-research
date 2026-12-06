import DirectReceipts
import GlobalIncidences

/-! Duplicate suppression for a static physical writer. An earlier price
covers every target of the writer, even when the targets use different lanes.
Scalar proposals retain the callback's current frontier and are outside this
physical-only rule. -/
noncomputable section

namespace UndirectedSSSP.DonorDedup
open scoped NNReal
open ProxyCalendar (Fire)
open PhysicalBusiness (Batch Body Donor Order Row)
open ExteriorWrites (slot FixedSource)
open RawRetirement (Covers)
open OriginalOutput (Graph Incident)
open NativeCuts (Cut)

variable {T V Id : Type*} [DecidableEq T] {g : Graph V ℝ≥0 Id} {point : T → V}

def physical {x : T} : Row g point x → Prop
  | .physical .. => True
  | .scalar .. | .hostWake .. => False

def paid {x : T} (bank : Body T) (price : ℝ≥0) : Row g point x → Prop
  | .physical y _ w _ lane => Covers (slot bank lane y) (price+w)
  | .scalar .. | .hostWake .. => False

private theorem no_write (raw : T → Option ℝ≥0) (y : T) (z : ℝ≥0)
    (covered : Covers (raw y) z) : RawRetirement.write raw y z = raw := by
  obtain ⟨old,stored,below⟩ := covered
  funext i
  by_cases same : i = y
  · subst i
    simp [RawRetirement.write, RawRetirement.improved, stored, below]
  · simp [RawRetirement.write, same]

private theorem no_put (bank : Body T) (y : T) (lane : Order) (z : ℝ≥0)
    (covered : Covers (slot bank lane y) z) : PhysicalBusiness.put bank y lane z = bank := by
  cases lane with
  | receipt =>
    have unchanged := no_write bank.bank.raw y z covered
    simp only [PhysicalBusiness.put, unchanged]
  | direct =>
    have unchanged := no_write bank.direct y z covered
    simp only [PhysicalBusiness.put, unchanged]
  | exterior =>
    have unchanged := no_write bank.exterior y z covered
    simp only [PhysicalBusiness.put, unchanged]

omit [DecidableEq T] in
theorem paid_mono {x : T} (bank : Body T) {old new : ℝ≥0} (smaller : old≤new)
    (r : Row g point x) (known : paid bank old r) : paid bank new r := by
  cases r with
  | physical y id w e lane =>
    obtain ⟨v,hv,below⟩ := known
    exact ⟨v,hv,below.trans (add_le_add_left smaller w)⟩
  | scalar | hostWake => exact known

theorem paid_rows_noop {x : T} (price : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row g point x))
    (acc : Body T × List ScalarExecution.Proposal) (already : ∀ r ∈ rs, paid acc.1 price r) :
    rs.foldl (fun a r => PhysicalBusiness.row price front r a) acc = acc := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have known := already r List.mem_cons_self
    have next : PhysicalBusiness.row price front r acc = acc := by
      cases r with
      | physical y id w edge lane =>
        change (PhysicalBusiness.put acc.1 y lane (price+w), acc.2) = acc
        rw [no_put acc.1 y lane (price+w) known]
      | scalar | hostWake => exact False.elim known
    rw [List.foldl_cons,next]
    exact ih (fun item h => already item (List.mem_cons_of_mem _ h))

def control {x : T} : Row g point x → Bool
  | .physical .. => false
  | .scalar .. | .hostWake .. => true

/-- When all physical targets already cover the price, replaying only control
rows produces the same bank and the same ordered scalar proposals. -/
theorem control_only {x : T} (price : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row g point x))
    (acc : Body T × List ScalarExecution.Proposal)
    (covered : ∀ r ∈ rs, physical r → paid acc.1 price r) :
    (rs.filter control).foldl (fun a r => PhysicalBusiness.row price front r a) acc =
      rs.foldl (fun a r => PhysicalBusiness.row price front r a) acc := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | physical y id w edge lane =>
      have known := covered (.physical y id w edge lane) List.mem_cons_self trivial
      have noChange : PhysicalBusiness.row price front (Row.physical y id w edge lane) acc = acc := by
        change (PhysicalBusiness.put acc.1 y lane (price+w), acc.2) = acc
        rw [no_put acc.1 y lane (price+w) known]
      simp only [List.filter_cons, control, Bool.false_eq_true, ite_false, List.foldl_cons, noChange]
      exact ih acc (fun item h => covered item (List.mem_cons_of_mem _ h))
    | scalar y id w edge target phase =>
      simp only [List.filter_cons, control, ite_true, List.foldl_cons]
      exact ih _ (fun item h => covered item (List.mem_cons_of_mem _ h))
    | hostWake target beta =>
      simp only [List.filter_cons, control, ite_true, List.foldl_cons]
      exact ih _ (fun item h => covered item (List.mem_cons_of_mem _ h))

def Static : Donor → Prop
  | .direct _ | .terminal _ => True
  | .ready .. => False

instance (d : Donor) : Decidable (Static d) := by
  cases d with
  | direct | terminal => exact isTrue trivial
  | ready => exact isFalse id

omit [DecidableEq T] in
theorem static_spent (batch : Batch g point) (fixed : Static batch.donor) (c : Fire)
    (snapshot running : Body T) {price : ℝ≥0} {flags : List Nat}
    (chosen : PhysicalBusiness.source batch c snapshot running = some (price,flags)) :
    flags = running.spent := by
  cases h : batch.donor with
  | direct address =>
    by_cases atAddress : c.address=address
    · cases got : snapshot.direct batch.ticket <;>
        simp_all [PhysicalBusiness.source]
    · simp [PhysicalBusiness.source,h,atAddress] at chosen
  | terminal address =>
    by_cases atAddress : c.address=address
    · cases got : snapshot.bank.done batch.ticket <;>
        simp_all [PhysicalBusiness.source]
    · simp [PhysicalBusiness.source,h,atAddress] at chosen
  | ready => rw [h] at fixed; exact False.elim fixed

def dominated (last : Option ℝ≥0) (price : ℝ≥0) : Bool :=
  last.any fun old => decide (old≤price)

omit [DecidableEq T] in
private theorem dominated_spec (last : Option ℝ≥0) (price : ℝ≥0) :
    dominated last price = true ↔ ∃ old, last = some old ∧ old≤price := by
  cases last <;> simp [dominated]

abbrev Acc (T : Type*) := Body T × List ScalarExecution.Proposal

/-- Dispatch an observed static writer only if its price improves. One cache
entry belongs to this writer's registered batch. The work output counts the
physical row visits. Selection and the cache probe are separate operations. -/
def sendCached (batch : Batch g point) (c : Fire) (snapshot : Body T)
    (front : Fire → Cut ℝ) (acc : Acc T) (last : Option ℝ≥0) :
    Acc T × Option ℝ≥0 × Nat :=
  match PhysicalBusiness.source batch c snapshot acc.1 with
  | none => (acc,last,0)
  | some (price,flags) =>
    if dominated last price then (acc,last,0)
    else
      let next := batch.rows.foldl (fun a r => PhysicalBusiness.row price front r a)
        ({acc.1 with spent := flags},acc.2)
      (next,some price,batch.rows.length)

theorem cached_send_exact (batch : Batch g point) (fixed : Static batch.donor)
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) (acc : Acc T) (last : Option ℝ≥0)
    (known : ∀ old, last = some old → ∀ r ∈ batch.rows, paid acc.1 old r) :
    (sendCached batch c snapshot front acc last).1 = PhysicalBusiness.send c snapshot front acc batch := by
  unfold sendCached PhysicalBusiness.send
  cases picked : PhysicalBusiness.source batch c snapshot acc.1 with
  | none => rfl
  | some pair =>
    obtain ⟨price,flags⟩ := pair
    by_cases seen : dominated last price = true
    · obtain ⟨old,hOld,le⟩ := (dominated_spec last price).mp seen
      have sameFlags := static_spent batch fixed c snapshot acc.1 picked
      have noChange := paid_rows_noop price front batch.rows acc
        (fun r hr => paid_mono acc.1 le r (known old hOld r hr))
      simp only [seen, ite_true, sameFlags]
      exact noChange.symm
    · simp [seen]

/-- An improving observation traverses precisely this writer's registered
rows and records that better price. -/
theorem improving_send (batch : Batch g point) (c : Fire) (snapshot : Body T)
    (front : Fire → Cut ℝ) (acc : Acc T) (last : Option ℝ≥0) (price : ℝ≥0) (flags : List Nat)
    (selected : PhysicalBusiness.source batch c snapshot acc.1 = some (price,flags))
    (strict : dominated last price = false) :
    (sendCached batch c snapshot front acc last).2 = (some price,batch.rows.length) := by
  simp [sendCached,selected,strict]

/-- Statically retain just the control rows for a duplicate donation. Their
identities and order are those of the original registered list. -/
structure CompiledWriter (g : Graph V ℝ≥0 Id) (point : T → V) where
  batch : Batch g point
  controls : List (Row g point batch.ticket)
  inherited : controls = batch.rows.filter control

def CompiledWriter.build (batch : Batch g point) : CompiledWriter g point :=
  ⟨batch,batch.rows.filter control,rfl⟩

/-- Reuse the precompiled control list for a duplicate donation even when its
frontier has changed. The final counter counts physical row visits. -/
def sendMixed (writer : CompiledWriter g point) (c : Fire) (snapshot : Body T)
    (front : Fire → Cut ℝ) (acc : Acc T) (last : Option ℝ≥0) : Acc T × Option ℝ≥0 × Nat :=
  match PhysicalBusiness.source writer.batch c snapshot acc.1 with
  | none => (acc,last,0)
  | some (price,flags) =>
    let start := ({acc.1 with spent := flags},acc.2)
    let process := fun rs => rs.foldl (fun a r => PhysicalBusiness.row price front r a) start
    if dominated last price then (process writer.controls,last,0)
    else (process writer.batch.rows,some price,writer.batch.rows.length-writer.controls.length)

theorem mixed_send_exact (writer : CompiledWriter g point) (fixed : Static writer.batch.donor)
    (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) (acc : Acc T) (last : Option ℝ≥0)
    (known : ∀ old, last = some old → ∀ r ∈ writer.batch.rows, physical r → paid acc.1 old r) :
    (sendMixed writer c snapshot front acc last).1 = PhysicalBusiness.send c snapshot front acc writer.batch := by
  unfold sendMixed PhysicalBusiness.send
  cases picked : PhysicalBusiness.source writer.batch c snapshot acc.1 with
  | none => rfl
  | some pair =>
    obtain ⟨price,flags⟩ := pair
    by_cases seen : dominated last price = true
    · obtain ⟨old,hOld,le⟩ := (dominated_spec last price).mp seen
      have sameFlags := static_spent writer.batch fixed c snapshot acc.1 picked
      have filtered := control_only price front writer.batch.rows acc
        (fun r hr kind => paid_mono acc.1 le r (known old hOld r hr kind))
      simp only [seen, ite_true, sameFlags, writer.inherited]
      exact filtered
    · simp [seen]

abbrev Cached (g : Graph V ℝ≥0 Id) (point : T → V) := CompiledWriter g point × Option ℝ≥0

def CachePaid (batch : Cached g point) (acc : Acc T) : Prop :=
  ∀ old, batch.2 = some old → ∀ r ∈ batch.1.batch.rows, physical r → paid acc.1 old r

/-- Static writers can use a remembered price. A ready writer retains the
original shared spent-set check. -/
def dispatch (entry : Cached g point) (c : Fire) (snapshot : Body T)
    (front : Fire → Cut ℝ) (acc : Acc T) : Acc T × Option ℝ≥0 × Nat :=
  if Static entry.1.batch.donor then sendMixed entry.1 c snapshot front acc entry.2
  else
    match PhysicalBusiness.source entry.1.batch c snapshot acc.1 with
    | none => (acc,entry.2,0)
    | some (price,flags) =>
      let next := entry.1.batch.rows.foldl (fun s r => PhysicalBusiness.row price front r s)
        ({acc.1 with spent := flags},acc.2)
      (next,entry.2,entry.1.batch.rows.length-entry.1.controls.length)

theorem dispatch_eq (entry : Cached g point) (c : Fire) (snapshot : Body T)
    (front : Fire → Cut ℝ) (acc : Acc T) (known : CachePaid entry acc) :
    (dispatch entry c snapshot front acc).1 = PhysicalBusiness.send c snapshot front acc entry.1.batch := by
  by_cases h : Static entry.1.batch.donor
  · simpa only [dispatch, ite_eq_left h] using mixed_send_exact entry.1 h c snapshot front acc entry.2 known
  · simp only [dispatch, ite_eq_right h, PhysicalBusiness.send]
    cases PhysicalBusiness.source entry.1.batch c snapshot acc.1 <;> rfl

/-- Every list position is a distinct registered writer slot. Preserve its
identity and replace only its remembered price. The total counts physical
row visits across the same ordered batch delivery. -/
def deliverCached (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) :
    List (Cached g point) → Acc T → Acc T × List (Cached g point) × Nat
  | [], acc => (acc,[],0)
  | first::rest, acc =>
    let picked := dispatch first c snapshot front acc
    let next := deliverCached c snapshot front rest picked.1
    (next.1,(first.1,picked.2.1)::next.2.1,picked.2.2+next.2.2)

theorem deliver_cached_eq (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ)
    (writers : List (Cached g point)) (acc : Acc T)
    (paidBefore : ∀ e ∈ writers, CachePaid e acc) :
    (deliverCached c snapshot front writers acc).1 =
      (writers.map (fun e => e.1.batch)).foldl (PhysicalBusiness.send c snapshot front) acc := by
  induction writers generalizing acc with
  | nil => rfl
  | cons first rest ih =>
    have eq := dispatch_eq first c snapshot front acc (paidBefore first List.mem_cons_self)
    have next (entry : Cached g point) (mem : entry ∈ rest) :
        CachePaid entry (dispatch first c snapshot front acc).1 := by
      rw [eq]
      intro old stored row known kind
      have earlier := paidBefore entry (List.mem_cons_of_mem _ mem) old stored row known kind
      cases row with
      | physical y id w edge lane =>
        exact ExteriorWrites.sends_keep c snapshot front [first.1.batch] acc y lane (old+w) earlier
      | scalar | hostWake => exact earlier
    simp only [deliverCached, List.map_cons, List.foldl_cons]
    rw [ih _ next, eq]

theorem deliver_cached_writers (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ)
    (writers : List (Cached g point)) (acc : Acc T) :
    ((deliverCached c snapshot front writers acc).2.1.map Prod.fst) = writers.map Prod.fst := by
  induction writers generalizing acc with
  | nil => rfl
  | cons writer rest ih =>
    simp only [deliverCached, List.map_cons, List.cons.injEq, true_and]
    exact ih _

/-- Existing chronological receipt correctness supplies the cache invariant
for a registered physical batch at any strictly later actual callback. -/
theorem later_snapshot_paid {A : Type*} [DecidableEq A]
    (rows : PhysicalBusiness.GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source : T) (batch : Batch g point)
    (registered : batch ∈ rows.batches)
    (past later : Fire × Body T) (price : ℝ≥0)
    (seen : past ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (observed : later ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (earlier : past.1.serial<later.1.serial) (offered : FixedSource batch past.1 past.2 price) :
    ∀ r ∈ batch.rows, physical r → paid later.2 price r := by
  intro r mem kind
  cases r with
  | physical y id w edge lane =>
    exact (DirectReceipts.forest rows seeds jobs source).thenRead past seen later observed earlier
      y lane (price+w) ⟨⟨batch,registered,price,offered,id,w,edge,mem,rfl⟩⟩
  | scalar | hostWake => exact False.elim kind

/-- A complete callback delivery agrees with the original business fold when
every remembered price has a matching, earlier physical writer in the actual
forest. The cache slots must follow the original registration order. -/
theorem deliver_cached_actual {A : Type*} [DecidableEq A]
    (rows : PhysicalBusiness.GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source : T) (later : Fire × Body T)
    (observed : later ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (front : Fire → Cut ℝ) (cache : List (Cached g point))
    (aligned : cache.map (fun e => e.1.batch) = rows.batches)
    (provenance : ∀ e ∈ cache, ∀ price, e.2 = some price →
      ∃ past ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples,
        past.1.serial<later.1.serial ∧ FixedSource e.1.batch past.1 past.2 price) :
    (deliverCached later.1 later.2 front cache (later.2,[])).1 = rows.deliver later.1 front later.2 := by
  have covered (e : Cached g point) (member : e ∈ cache) : CachePaid e (later.2,[]) := by
    intro price recorded
    obtain ⟨past,seen,earlier,offered⟩ := provenance e member price recorded
    have registered := aligned ▸ List.mem_map.mpr ⟨e,member,rfl⟩
    exact later_snapshot_paid rows seeds jobs source e.1.batch registered past later
      price seen observed earlier offered
  rw [deliver_cached_eq later.1 later.2 front cache (later.2,[]) covered, aligned]
  rfl

/-- The optimized dispatch agrees with the real business pass at a later
callback, with the cache entry supplied by a recorded writer. Prior batches
in that callback may have improved any of its destination slots further. -/
theorem cached_actual {A : Type*} [DecidableEq A]
    (rows : PhysicalBusiness.GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source : T) (batch : Batch g point)
    (registered : batch ∈ rows.batches) (onlyPhysical : ∀ r ∈ batch.rows, physical r)
    (fixed : Static batch.donor) (past later : Fire × Body T) (price : ℝ≥0)
    (seen : past ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (observed : later ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (earlier : past.1.serial<later.1.serial) (offered : FixedSource batch past.1 past.2 price)
    (front : Fire → Cut ℝ) (preceding : List (Batch g point)) :
    let acc := preceding.foldl (PhysicalBusiness.send later.1 later.2 front) (later.2,[])
    (sendCached batch later.1 later.2 front acc (some price)).1 =
      PhysicalBusiness.send later.1 later.2 front acc batch := by
  apply cached_send_exact batch fixed
  intro old same row member
  cases Option.some.inj same
  have atSnapshot := later_snapshot_paid rows seeds jobs source batch registered past later
    price seen observed earlier offered row member (onlyPhysical row member)
  cases row with
  | physical y id w edge lane =>
    exact ExteriorWrites.sends_keep later.1 later.2 front preceding (later.2,[]) y lane (price+w) atSnapshot
  | scalar | hostWake => exact atSnapshot

/-- At a real later callback, a precompiled mixed writer retains its scalar
proposals while suppressing already paid physical writes. -/
theorem mixed_actual {A : Type*} [DecidableEq A]
    (rows : PhysicalBusiness.GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source : T) (writer : CompiledWriter g point)
    (registered : writer.batch ∈ rows.batches) (fixed : Static writer.batch.donor)
    (past later : Fire × Body T) (price : ℝ≥0)
    (seen : past ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (observed : later ∈ (GraphForest.run rows seeds jobs (GraphForest.initial source)).samples)
    (earlier : past.1.serial<later.1.serial) (offered : FixedSource writer.batch past.1 past.2 price)
    (front : Fire → Cut ℝ) (preceding : List (Batch g point)) :
    let acc := preceding.foldl (PhysicalBusiness.send later.1 later.2 front) (later.2,[])
    (sendMixed writer later.1 later.2 front acc (some price)).1 =
      PhysicalBusiness.send later.1 later.2 front acc writer.batch := by
  apply mixed_send_exact writer fixed
  intro old same row member kind
  cases Option.some.inj same
  have atSnapshot := later_snapshot_paid rows seeds jobs source writer.batch registered past later
    price seen observed earlier offered row member kind
  cases row with
  | physical y id w edge lane =>
    exact ExteriorWrites.sends_keep later.1 later.2 front preceding (later.2,[]) y lane (price+w) atSnapshot
  | scalar | hostWake => exact atSnapshot

/-- The count of deliveries to this writer's registered row list. Every
observation supplies its snapshot price, if one is present. -/
def improvements : Option ℝ≥0 → List (Option ℝ≥0) → Nat
  | _, [] => 0
  | last, none::more => improvements last more
  | last, some z::more =>
    if dominated last z then improvements last more
    else 1 + improvements (some z) more

/-- A fixed settled writer's attempts are either empty or have the same
price. Its row list is therefore visited at most once. -/
theorem stable_improvements (price : ℝ≥0) (observations : List (Option ℝ≥0))
    (stable : ∀ z, some z ∈ observations → z=price) :
    improvements none observations ≤ 1 := by
  have already (trace : List (Option ℝ≥0)) (same : ∀ z, some z ∈ trace → z=price) :
      improvements (some price) trace = 0 := by
    induction trace with
    | nil => rfl
    | cons obs trace ih =>
      have rest := ih (fun z hz => same z (List.mem_cons_of_mem _ hz))
      cases obs with
      | none => exact rest
      | some key =>
        have eq := same key List.mem_cons_self
        simpa [improvements, dominated, eq] using rest
  induction observations with
  | nil => decide
  | cons obs trace ih =>
    have rest : ∀ z, some z ∈ trace → z=price := fun z h => stable z (List.mem_cons_of_mem _ h)
    cases obs with
    | none => exact ih rest
    | some key =>
      have eq := stable key List.mem_cons_self
      simp [improvements,dominated,eq,already trace rest]

/-- After a writer has its least possible price, later observations cannot
cause another traversal of its rows. -/
theorem improvements_at_minimum (price : ℝ≥0) (before after : List (Option ℝ≥0))
    (unobserved : ∀ q, some q ∉ before) (lower : ∀ q, some q ∈ after → price≤q) :
    improvements none (before ++ some price :: after) = 1 := by
  have finished (suffix : List (Option ℝ≥0)) (paid : ∀ q, some q ∈ suffix → price≤q) :
      improvements (some price) suffix = 0 := by
    induction suffix with
    | nil => rfl
    | cons head tail ih =>
      have rest := ih (fun q h => paid q (List.mem_cons_of_mem _ h))
      cases head with
      | none => exact rest
      | some q =>
        have below := paid q List.mem_cons_self
        simpa [improvements,dominated,below] using rest
  induction before with
  | nil => simp [improvements,dominated,finished after lower]
  | cons obs rest ih =>
    cases obs with
    | none => exact ih (fun q got => unobserved q (List.mem_cons_of_mem _ got))
    | some q => exact (unobserved q List.mem_cons_self).elim

theorem direct_two_improvements : improvements none [some 2,some 1] = 2 := by
  norm_num [improvements,dominated]

omit [DecidableEq T] in
/-- A collection of static writers with one settled value per writer costs at
most the total number of rows registered for them. -/
theorem stable_writers_rows (writers : List (Batch g point)) (fee : Batch g point → Nat)
    (observations : Batch g point → List (Option ℝ≥0))
    (settled : ∀ writer ∈ writers, ∃ price, ∀ z, some z ∈ observations writer → z=price) :
    (writers.map (fun writer => fee writer * improvements none (observations writer))).sum ≤
      (writers.map fee).sum := by
  induction writers with
  | nil => rfl
  | cons writer writers ih =>
    obtain ⟨price,same⟩ := settled writer List.mem_cons_self
    have charge := Nat.mul_le_mul_left (fee writer) (stable_improvements price _ same)
    have rest := ih (fun w hw => settled w (List.mem_cons_of_mem _ hw))
    simpa [Nat.mul_one] using Nat.add_le_add charge rest

section Terminal

variable {A : Type*} [DecidableEq A]
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows)

private def KeepsRetired (book : Book A T) : Prop :=
  ∀ sample ∈ book.samples, ∀ i z, sample.2.bank.done i = some z → book.physical.bank.done i = some z

omit [DecidableEq A] in
private theorem callback_keeps_retired (p : GraphRows g point) (ports : ClosedPhysicalRoot.Ports A T)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (b : Book A T) (prior : KeepsRetired b) :
    KeepsRetired (ClosedPhysicalRoot.work ports p cuts a key b).1 := by
  let c := ClosedPhysicalRoot.event ports a key b.next
  let admit := ClosedPhysicalRoot.gate ports cuts
  let snap := p.passive admit c b.physical
  let front := fun y => cuts (ports.destination y)
  let e : RawRetirement.Event T ℝ≥0 := ⟨[],admit c⟩
  have unchanged := (GlobalIncidences.logged_facts (RawRetirement.InCut e) p.internal p.tickets
    p.tickets.length b.physical.bank).2.2.2
  rw [GlobalIncidences.logged_bank] at unchanged
  intro sample recorded i z got
  change sample ∈ (c,snap)::b.samples at recorded
  change (p.deliver c front snap).1.bank.done i = some z
  rw [GlobalIncidences.deliver_done]
  rcases List.mem_cons.mp recorded with rfl | earlier
  · exact got
  · have was := prior sample earlier i z got
    exact (unchanged i (by rw [was]; simp)).trans was

private theorem forest_keeps_retired (p : GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source : T) :
    KeepsRetired (GraphForest.run p seeds jobs (GraphForest.initial source)) := by
  have all (rs : List (GraphForest.Root A T)) (book : Book A T) (prior : KeepsRetired book) :
      KeepsRetired (GraphForest.run p seeds rs book) := by
    induction rs generalizing book with
    | nil => exact prior
    | cons j rest ih =>
      by_cases active : GraphForest.rootEnabled seeds book j.ports.root
      · have next : KeepsRetired (j.run p book) :=
          GraphForest.pass j.ports p (callback_keeps_retired p j.ports) _ id _ prior
        simpa [GraphForest.run,active] using ih _ next
      · simpa [GraphForest.run,active] using ih _ prior
  exact all jobs _ (by simp [KeepsRetired, GraphForest.initial])

/-- The prices actually visible to a terminal writer at callbacks to its
address, listed in chronological order. -/
def terminalPrices (book : Book A T) (ticket : T) (address : Nat) : List (Option ℝ≥0) :=
  book.samples.reverse.map (fun r => if r.1.address=address then r.2.bank.done ticket else none)

theorem actual_terminal_stable (p : GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source ticket : T) (address : Nat) :
    let book := GraphForest.run p seeds jobs (GraphForest.initial source)
    ∃ price, ∀ q, some q ∈ terminalPrices book ticket address → q=price := by
  let book := GraphForest.run p seeds jobs (GraphForest.initial source)
  change ∃ price, ∀ q, some q ∈ terminalPrices book ticket address → q=price
  refine ⟨(book.physical.bank.done ticket).getD 0, ?_⟩
  intro q mem
  obtain ⟨r, hr, value⟩ := List.mem_map.mp mem
  have found : r.2.bank.done ticket = some q := by
    split at value
    · exact value
    · contradiction
  have stored := forest_keeps_retired p seeds jobs source r (List.mem_reverse.mp hr) ticket q found
  change book.physical.bank.done ticket = some q at stored
  simp [stored]

/-- Each terminal writer in the actual callback forest pays for its registered
physical rows once. Writer IDs can index this same list of batches. -/
theorem actual_terminal_rows (p : GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) (source : T) :
    let book := GraphForest.run p seeds jobs (GraphForest.initial source)
    let readings := fun writer : Batch g point => match writer.donor with
      | .terminal address => terminalPrices book writer.ticket address
      | _ => []
    let fee := fun writer : Batch g point => writer.rows.length - (CompiledWriter.build writer).controls.length
    (p.batches.map (fun writer => fee writer * improvements none (readings writer))).sum ≤
      (p.batches.map fee).sum := by
  apply stable_writers_rows
  intro writer _
  cases choice : writer.donor with
  | terminal address => exact actual_terminal_stable p seeds jobs source writer.ticket address
  | direct | ready => exact ⟨0,by simp⟩

/-- The prices actually visible to a direct writer at callbacks to its native
address, listed in chronological order. -/
def directPrices (book : Book A T) (ticket : T) (address : Nat) : List (Option ℝ≥0) :=
  book.samples.reverse.map (fun r => if r.1.address=address then r.2.direct ticket else none)

/-- The first exact direct observation pays for the registered rows once.
All later prices are bounded below by that price by path feasibility. -/
theorem actual_direct_first_exact (p : GraphRows g point) (seeds : List Nat)
    (jobs : List (GraphForest.Root A T)) {source ticket : T} (address : Nat) (price : ℝ≥0)
    (shortest : OriginalOutput.IsDistance g (point source) (point ticket) price)
    (before after : List (Option ℝ≥0))
    (first : directPrices (GraphForest.run p seeds jobs (GraphForest.initial source)) ticket address =
      before ++ some price :: after) (unobserved : ∀ q, some q ∉ before) :
    improvements none (directPrices (GraphForest.run p seeds jobs (GraphForest.initial source)) ticket address) = 1 := by
  let book := GraphForest.run p seeds jobs (GraphForest.initial source)
  have lower : ∀ q, some q ∈ directPrices book ticket address → price≤q := by
    intro q mem
    obtain ⟨r,hr,value⟩ := List.mem_map.mp mem
    have read : r.2.direct ticket = some q := by
      split at value
      · exact value
      · contradiction
    have truePrice := (DirectReceipts.honest p seeds jobs (point source) source rfl).2 r (List.mem_reverse.mp hr)
    exact shortest.2 q (truePrice.2.1 ticket q read)
  rw [first]
  apply improvements_at_minimum price before after unobserved
  intro q hq
  apply lower q
  rw [show directPrices book ticket address = before ++ some price :: after from first]
  exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hq))

end Terminal

end UndirectedSSSP.DonorDedup
