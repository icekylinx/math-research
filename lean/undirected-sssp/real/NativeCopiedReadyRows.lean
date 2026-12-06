import NativeCopiedAdmission
import NativeReadyChronology

/-! The copied physical register assigns each once-only ready batch a
distinct dense consumption identifier, including independent source,
head and proxy launch copies. The actual calendar can select that
registered item even when a different sentinel performed its first send. -/

noncomputable section
namespace UndirectedSSSP.NativeCopiedReadyRows

open scoped NNReal
open NativeRoles (Address Operation Edges Table)
open NativeCopiedRows (Copy Placement Registered register compiled)
open PhysicalBusiness (Batch GraphRows Row Donor)
open ProxyCalendar (Fire)

variable {n m c b : Nat} {edges : Edges n m}

private theorem flat_unique {xs : List α} (distinct : xs.Nodup) (f : α → List β) (tag : β → α)
    (groups : ∀ a ∈ xs, (f a).Nodup) (whereFrom : ∀ a v, v ∈ f a → tag v = a) :
    (xs.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨groups,distinct.imp fun {a b} away v first second =>
    away ((whereFrom a v first).symm.trans (whereFrom b v second))⟩

theorem registered_nodup (ops : List (Operation edges)) (layout : Placement n c)
    (permits : Registered edges c → Bool) : (register ops layout permits).Nodup := by
  rw [NativeCopiedRows.register_eq_filter]
  apply List.Nodup.filter
  let pair := fun (p : Operation edges × Nat) (x y z : Fin c) => (⟨p.2,p.1,x,y,z⟩ : Registered edges c)
  let copies := List.finRange c
  have ks (p : Operation edges × Nat) (x y : Fin c) : (copies.map (pair p x y)).Nodup :=
    (List.nodup_finRange c).map (fun _ _ h => congrArg Registered.launchSlot h)
  have js (p : Operation edges × Nat) (x : Fin c) : (copies.flatMap fun y => copies.map (pair p x y)).Nodup := by
    apply flat_unique (List.nodup_finRange c) _ Registered.toSlot (fun y _ => ks p x y)
    rintro _ _ member
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    rfl
  have is (p : Operation edges × Nat) : (copies.flatMap fun x => copies.flatMap fun y => copies.map (pair p x y)).Nodup := by
    apply flat_unique (List.nodup_finRange c) _ Registered.fromSlot (fun x _ => js p x)
    rintro _ _ member
    obtain ⟨y,_,zy⟩ := List.mem_flatMap.mp member
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp zy
    rfl
  have numbered : ops.zipIdx.Nodup := by
    apply List.Nodup.of_map Prod.snd
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  apply flat_unique numbered _ (fun r => (r.op,r.ordinal)) (fun p _ => is p)
  rintro _ _ member
  obtain ⟨x,_,atX⟩ := List.mem_flatMap.mp member
  obtain ⟨y,_,atY⟩ := List.mem_flatMap.mp atX
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp atY
  rfl

theorem item_ids (ops : List (Operation edges)) (layout : Placement n c) (permits : Registered edges c → Bool) :
    ((register ops layout permits).map Registered.item).Nodup :=
  (registered_nodup ops layout permits).map_on fun _ x _ y => NativeCopiedRows.unique_item x y

def itemId {V Id T : Type*} {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (batch : Batch g point) : Option Nat :=
  match batch.donor with
  | .ready id .. => some id
  | _ => none

private theorem batch_id (data : Table n b) (layout : Placement n c) (r : Registered edges c) (k : Nat)
    (present : (r.batch data layout).bind itemId = some k) : k = r.item := by
  cases dispatch : r.op.dispatch with
  | passive => simp [Registered.batch,dispatch] at present
  | direct a => cases h : layout.live ⟨a,r.fromSlot⟩ <;> simp [Registered.batch,dispatch,h,itemId] at present
  | terminal a => cases h : layout.live ⟨a,r.launchSlot⟩ <;> simp [Registered.batch,dispatch,h,itemId] at present
  | ready =>
    cases h : layout.live ⟨⟨r.tail.site,.sentinel⟩,r.launchSlot⟩ <;>
      simp [Registered.batch,dispatch,h,itemId] at present
    exact present.symm

private theorem ids_sublist (data : Table n b) (layout : Placement n c) (rs : List (Registered edges c)) :
    ((rs.filterMap (Registered.batch data layout)).filterMap itemId).Sublist (rs.map Registered.item) := by
  rw [List.filterMap_filterMap]
  induction rs with
  | nil => exact .slnil
  | cons row rest ih =>
    cases h : (row.batch data layout).bind itemId with
    | none => simpa only [List.filterMap_cons,h,List.map_cons] using ih.cons _
    | some k =>
      have eq := batch_id data layout row k h
      subst k
      simpa only [List.filterMap_cons,h,List.map_cons] using ih.cons_cons row.item

theorem compiled_ids (data : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c → Bool) :
    ((compiled data factor layout permits).batches.filterMap itemId).Nodup := by
  let stream := register (NativeRoles.operations edges data factor) layout permits
  let raw := stream.filterMap (Registered.batch data layout)
  have numbers : (raw.filterMap itemId).Nodup :=
    (item_ids _ layout permits).sublist (ids_sublist data layout stream)
  have keep (rest : List Nat) (empty : rest = []) : (raw.filterMap itemId ++ rest).Nodup := by
    simpa only [empty,List.append_nil] using numbers
  change ((raw ++ _).filterMap itemId).Nodup
  rw [List.filterMap_append]
  apply keep
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k found
  obtain ⟨batch,there,id⟩ := List.mem_filterMap.mp found
  obtain ⟨wake,_,selected⟩ := List.mem_flatMap.mp there
  obtain ⟨i,_,targets⟩ := List.mem_flatMap.mp selected
  obtain ⟨j,_,built⟩ := List.mem_filterMap.mp targets
  change (if _ then some _ else none) = some batch at built
  split at built
  · cases Option.some.inj built
    contradiction
  · contradiction

abbrev proxy (row : Registered edges c) : Copy n c := ⟨⟨row.tail.site,.sentinel⟩,row.launchSlot⟩

abbrev stamp (data : Table n b) (layout : Placement n c) (row : Registered edges c) :=
  NativeCopiedRows.fire data layout (proxy row)

def batch (data : Table n b) (layout : Placement n c) (row : Registered edges c) :
    Batch (OriginalRows.graph edges) (@Copy.site n c) :=
  let f := stamp data layout row
  ⟨row.tail,.ready row.item f.root f.body f.container,[row.business data layout]⟩

private theorem distinct {V Id T : Type*} {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
    (b : Batch g point) (id : Nat) : ReadyItems.Distinct id b ↔ itemId b ≠ some id := by
  unfold ReadyItems.Distinct itemId
  cases b.donor <;> simp

/-- Registration includes proofs that no other actual batch before or
after the chosen one can spend its bit. Its item key belongs to the
physical receipt copy while its stamp belongs to the launch sentinel. -/
def item (data : Table n b) (factor : ℝ≥0) (layout : Placement n c) (permits : Registered edges c → Bool)
    (r : Registered edges c) (registered : r ∈ register (NativeRoles.operations edges data factor) layout permits)
    (ready : r.op.dispatch = .ready) (live : layout.live (proxy r) = true) :
    ReadyItems.Registration (compiled data factor layout permits) := by
  let B := batch data layout r
  have built : r.batch data layout = some B := by
    simp [Registered.batch,ready,live,proxy,B,batch,stamp]
  have listed := NativeCopiedRows.compiled_emit data factor layout permits registered built
  let prefixRows := (List.append_of_mem listed).choose
  let tailRows := (List.append_of_mem listed).choose_spec.choose
  have split : (compiled data factor layout permits).batches = prefixRows ++ B :: tailRows :=
    (List.append_of_mem listed).choose_spec.choose_spec
  have ids := compiled_ids data factor layout permits
  rw [split,List.filterMap_append,List.filterMap_cons,show itemId B = some r.item from rfl] at ids
  have both := List.nodup_append.mp ids
  refine ⟨B,r.item,(stamp data layout r).root,(stamp data layout r).body,(stamp data layout r).container,
    rfl,prefixRows,tailRows,split,?_,?_⟩
  · intro other found
    exact (distinct other r.item).mpr fun eq => both.2.2 r.item (List.mem_filterMap.mpr ⟨_,found,eq⟩)
      r.item List.mem_cons_self rfl
  · intro other found
    exact (distinct other r.item).mpr fun eq => (List.nodup_cons.mp both.2.1).1 (List.mem_filterMap.mpr ⟨_,found,eq⟩)

/-- Different physical sentinels can serve the same selected ready
receipt precisely when their root, body and active container agree. -/
structure Scope (data : Table n b) (layout : Placement n c) (a : Copy n c) (r : Registered edges c) : Prop where
  first : a.role.role = .sentinel
  root : layout.root a = layout.root (proxy r)
  body : (NativeCopiedRows.fire data layout a).body = (stamp data layout r).body
  container : layout.container a = layout.container (proxy r)

open NativeGroupedSolve (Parameters geometry)
open NativeCopiedReceipts (compiled)
open NativeCopiedSolve (Layout)
open NativeCopiedAdmission (Seen jobs)
open ExecutableFrontend (InputEdges SourceMask)

variable {r : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient} {params : Parameters}

/-- A compatible sentinel that finds a specific copied ticket retired
is backed by an actual consumer at or before it. That earlier consumer
used the same ticket, original scalar row and its own archived native
frontier at the requested physical head. -/
theorem earlier (L : Layout q params c r) (ordered : NativeCopiedAdmission.Ordered L)
    {a : Copy q.addresses.size c} (ideal : Seen L a) (row : Registered (HardeningPipeline.edges q.numerical) c)
    (registered : row ∈ register (NativeRoles.operations _ (NativeRoles.table (geometry q params)) params.guard)
      L.placement L.permits) (ready : row.op.dispatch = .ready) (live : L.placement.live (proxy row) = true)
    (scope : Scope (NativeRoles.table (geometry q params)) L.placement a row) (z : ℝ≥0)
    (retired : ideal.record.2.bank.done row.tail = some z)
    {real : row.op.head.role.real = true} (effect : row.op.effect = .scalar real) :
    let data := NativeRoles.table (geometry q params)
    let goal := NativeCopiedRows.fire data L.placement row.head
    let price := (z : ℝ) + ((HardeningPipeline.edges q.numerical).get row.op.id).weight + (NativeRoles.phase data row.op.head).offset
    ∃ past ∈ ideal.root.samples, past.reading.event.serial ≤ ideal.record.1.serial ∧
      past.reading.event.root = L.placement.root a ∧ past.snapshot.bank.done row.tail = some z ∧
      ProxyCalendar.emit past.reading.event goal price (fun _ => past.reading.cut (ideal.root.job.location.address
        (ideal.root.job.location.ports.destination goal))) ∈ ideal.root.after.offers := by
  intro data goal price
  let paid := item data params.guard L.placement L.permits row registered ready live
  have member := (NativeRootForest.entered (NativeCopiedReceipts.compiled L) L.seeds (jobs L)
    (GraphForest.initial L.source) ideal.root ideal.opened).1
  obtain ⟨j,listed,found⟩ := List.mem_map.mp member
  have templates := L.templates j listed
  rw [found] at templates
  have matchAt : ReadyItems.Matching paid ideal.record.1 := by
    change ideal.sample.reading.event.kind = _ ∧ ideal.sample.reading.event.root = _ ∧
      ideal.sample.reading.event.body = _ ∧ ideal.sample.reading.event.container = _
    rw [ideal.logged.template]
    change (ideal.root.job.location.ports.template ideal.sample.handle).kind = _ ∧
      ideal.root.job.id = _ ∧ (ideal.root.job.location.ports.template ideal.sample.handle).body = _ ∧
      (ideal.root.job.location.ports.template ideal.sample.handle).container = _
    rw [ideal.handle,templates]
    exact ⟨by change a.role.role.kind = _; rw [scope.first]; rfl,ideal.home.trans scope.root,scope.body,scope.container⟩
  have history := NativeReadyChronology.opened_history (NativeCopiedReceipts.compiled L) paid L.seeds (jobs L) ordered
    L.source ideal.root ideal.opened (ideal.home.trans scope.root)
  obtain ⟨past,actual,order,sent⟩ := history.observed ideal.sample ideal.archived matchAt z retired
  refine ⟨past,actual,order,sent.1.2.1.trans scope.root.symm,sent.2.1,?_⟩
  apply sent.2.2 (row.business data L.placement) (List.mem_singleton_self _) goal price
  simp [RegisteredReceivers.intended,Registered.business,effect,goal,price]

end UndirectedSSSP.NativeCopiedReadyRows
