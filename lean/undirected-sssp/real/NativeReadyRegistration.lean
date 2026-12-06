import NativeSoftDemand

/-! A selected tight interior step supplies an actual original-ID
ready row. The registration proof uses the allocated once-only batch
ID and the real callback's typed container metadata. -/

noncomputable section

namespace UndirectedSSSP.NativeReadyRegistration

open scoped NNReal
open NativeRoles (Address Role Operation ReadyPlacement)
open NativeSelectedPaths (Context Seen graph initial)
open NativeExteriorWriters (cache input)
open NativeReadyActivation (J receipt ReadySend SameContainer Served)
open NativeActivePropagation (ActiveHead)
open NativeBodyPaths (BodySite)
open NativeSoftDemand (ReadyDispatch)
open OriginalOutput (Incident)
open PhysicalBusiness (Batch Donor GraphRows)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}

def readyOperation (id : Fin m) {x y : Fin n} (edge : Incident (graph es) id x ((input es).get id).weight y)
    {role : Role} (active : ActiveHead role) : Operation (input es) :=
  NativeRoles.attach (input es) id x y edge ⟨.receipt,.ready⟩ ⟨role,.scalar active.real⟩

theorem readyOperation_compiled (C : Context g) {j : Fin g.bodyCount} {x y : Fin n}
    (tail : BodySite g j x) (head : BodySite g j y) (id : Fin m)
    (edge : Incident (graph es) id x ((input es).get id).weight y) {role : Role} (active : ActiveHead role) :
    readyOperation id edge active ∈ NativeRoles.operations (input es) (cache g) C.factor := by
  apply NativeRoles.directed_mem_operations (cache g) C.factor id edge
  have isInterior := NativeRoles.interior_of_body (cache g) tail.1 head.1 tail.2 head.2
  unfold NativeRoles.directed
  simp only [isInterior,ite_true,List.mem_append]
  apply Or.inr
  apply List.mem_flatMap.mpr
  refine ⟨⟨.receipt,.ready⟩,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),?_⟩
  apply List.mem_map.mpr
  refine ⟨⟨role,.scalar active.real⟩,?_,rfl⟩
  rcases active with same | same | same <;> subst role
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

abbrev RoleBatch (es : OriginalMarks.Original n m) := Batch (graph es) Address.site

def itemId (batch : RoleBatch es) : Option Nat :=
  match batch.donor with
  | .ready id _ _ _ => some id
  | _ => none

/-- The number registered by each ready batch is consumed exactly
once in the actual compiled stream. -/
def OnceIds (C : Context g) : Prop :=
  (C.rows.batches.filterMap itemId).Nodup

private theorem differs (batch : RoleBatch es) (id : Nat) :
    ReadyItems.Distinct id batch ↔ itemId batch ≠ some id := by
  unfold ReadyItems.Distinct itemId
  cases batch.donor <;> simp

private theorem split_at {T : Type*} {xs : List T} {x : T} (found : x ∈ xs) :
    ∃ before after, xs = before ++ x :: after := by
  induction xs with
  | nil => nomatch found
  | cons first later ih =>
    rcases List.mem_cons.mp found with rfl | rest
    · exact ⟨[],later,rfl⟩
    · obtain ⟨before,after,split⟩ := ih rest
      exact ⟨first::before,after,congrArg (first::·) split⟩

private def registration (C : Context g) (ids : OnceIds C) (batch : RoleBatch es)
    {id root body container : Nat} (mode : batch.donor = .ready id root body container)
    (found : batch ∈ C.rows.batches) : ReadyItems.Registration C.rows := by
  let before := Classical.choose (split_at found)
  let after := Classical.choose (Classical.choose_spec (split_at found))
  have split : C.rows.batches = before ++ batch :: after :=
    Classical.choose_spec (Classical.choose_spec (split_at found))
  have chosen : itemId batch = some id := by simp [itemId,mode]
  unfold OnceIds at ids
  rw [split,List.filterMap_append,List.filterMap_cons,chosen] at ids
  have leftAbsent : id ∉ before.filterMap itemId := fun earlier =>
    (List.nodup_append.mp ids).2.2 id earlier id (List.mem_cons_self ..) rfl
  have rightAbsent := (List.nodup_cons.mp (List.nodup_append.mp ids).2.1).1
  refine ⟨batch,id,root,body,container,mode,before,after,split,?_,?_⟩
  · intro row earlier
    exact (differs row id).mpr (fun same => leftAbsent (List.mem_filterMap.mpr ⟨row,earlier,same⟩))
  · intro row later
    exact (differs row id).mpr (fun same => rightAbsent (List.mem_filterMap.mpr ⟨row,later,same⟩))

/-- The typed numbered step and its allocated ready placement supply
a real ready item. All physical price and original incidence fields
are computed from that original step. -/
theorem registered_send (C : Context g) (ids : OnceIds C) (dist : Fin n → ℝ≥0)
    {j : Fin g.bodyCount} {x y : Fin n} (tail : BodySite g j x) (head : BodySite g j y)
    (id : Fin m) (edge : Incident (graph es) id x ((input es).get id).weight y)
    (tight : dist x + ((input es).get id).weight = dist y) {role : Role} (active : ActiveHead role)
    (placement : ReadyPlacement) (assigned : C.ready (readyOperation id edge active) = some placement) :
    ∃ send : ReadySend C dist x ⟨y,role⟩, send.id = id ∧ send.item.id = placement.item ∧
      send.item.root = placement.root ∧ send.item.body = placement.body ∧ send.item.container = placement.container := by
  let op := readyOperation id edge active
  let batch : RoleBatch es := ⟨receipt x,.ready placement.item placement.root placement.body placement.container,
    [op.row (cache g) C.placed]⟩
  have installed : batch ∈ C.rows.batches := by
    unfold NativeSelectedPaths.Context.rows NativeRoles.compile
    apply List.mem_append_left
    apply List.mem_filterMap.mpr
    exact ⟨op,readyOperation_compiled C tail head id edge active,by
      change NativeRoles.Operation.batch (cache g) C.placed C.ready op = some batch
      unfold NativeRoles.Operation.batch
      change (C.ready op).map (fun a => _ ) = some batch
      rw [assigned]
      rfl⟩
  let item := registration C ids batch rfl installed
  have donor : item.batch.ticket = receipt x := rfl
  exact ⟨⟨id,item,donor,edge,tight,List.mem_singleton_self _⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- Every assigned typed handle of a job is placed in that job's
own physical root. This datum is available before the run, and
supplies home evidence for any archived sample. -/
def OwnedHandles (C : Context g) : Prop :=
  ∀ job ∈ C.jobs, ∀ site a, job.location.handle site = some a → job.id = C.placed.root a

theorem matching (C : Context g) {dist : Fin n → ℝ≥0} {limit : Fin n → ℝ}
    {x : Fin n} {target : Address n} (send : ReadySend C dist x target) (current : Served C dist limit x)
    (root : send.item.root = C.placed.root (J x))
    (body : send.item.body = (((cache g).get x).body.map Fin.val).getD 0)
    (container : send.item.container = C.placed.container (J x)) :
    ReadyItems.Matching send.item current.event.record.1 := by
  let seen := current.event
  have present := (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) seen.rootRun seen.opened).1
  obtain ⟨bottom,ports⟩ := C.ports seen.rootRun.job present
  unfold ReadyItems.Matching
  change seen.sample.reading.event.kind = .firstGroup ∧ seen.sample.reading.event.root = send.item.root ∧
    seen.sample.reading.event.body = send.item.body ∧ seen.sample.reading.event.container = send.item.container
  rw [seen.logged.template,ports,seen.handle]
  exact ⟨rfl,seen.home.trans (current.scope.1.trans root.symm),
    (congrArg (fun (a : Option (Fin g.bodyCount)) => (a.map Fin.val).getD 0) current.scope.2.2).trans body.symm,
    current.scope.2.1.trans container.symm⟩

/-- Ambient ownership of archived handles comes from the same
chronological plan that produced them, even for the earlier observer
which actually consumed the ready item. -/
theorem dispatch (C : Context g) (owned : OwnedHandles C) {dist : Fin n → ℝ≥0} {limit : Fin n → ℝ}
    {x : Fin n} {target : Address n} (send : ReadySend C dist x target) (current : Served C dist limit x)
    (root : send.item.root = C.placed.root (J x))
    (body : send.item.body = (((cache g).get x).body.map Fin.val).getD 0)
    (container : send.item.container = C.placed.container (J x)) :
    ReadyDispatch send current := by
  refine ⟨matching C send current root body container,?_⟩
  intro sample member
  let r := current.event.rootRun
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs (initial (s := s)) r current.event.opened
  have start : PhysicalBusiness.Sound (graph es) s Address.site (initial (s := s)).physical :=
    PhysicalBusiness.initial_sound _ _ _ (NativeSelectedPaths.hard s) rfl
  have sound := (NativeRootForest.run_sound C.rows C.seeds C.jobs (initial (s := s)) start).2 r current.event.opened |>.1
  have known := NativePhysicalCalendar.initial_valid r.job.location C.rows r.before (r.job.quote r.before)
    (r.job.opening r.before) s sound
  have logged := (NativePhysicalCalendar.run_spec r.job.location C.rows (r.job.layout r.before) (r.job.opening r.before)
    (r.job.cap r.before) (r.job.window_bounds r.before) (r.job.initial r.before) s known).1.2
  change sample ∈ r.result.1.samples at member
  rw [actual] at member
  exact owned r.job (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) r current.event.opened).1
    _ _ (logged sample member).assigned

end UndirectedSSSP.NativeReadyRegistration
