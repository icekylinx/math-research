import NativeRootReceipts
import ReadyItems
import BusinessIndex

/-! Compile placed ready operations into one once-only physical batch per
numbered group. The indexed group contains all outgoing rows for that
ticket and first-group destination, while ordinary direct and terminal
writers keep their previous registrations. -/

noncomputable section

namespace UndirectedSSSP.NativeRoleReady

open scoped NNReal
open NativeRoles (Address Placement Operation)
open PhysicalBusiness (Batch Donor GraphRows Row)
open ProxyCalendar (Fire)

variable {n m k r : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}
variable {geometry : HardeningPipeline.Geometry es p}

abbrev Op (es : OriginalMarks.Original n m) := Operation (HardeningPipeline.edges es)
abbrev RoleRows (es : OriginalMarks.Original n m) := GraphRows (OriginalRows.graph (HardeningPipeline.edges es)) Address.site
abbrev RoleBatch (es : OriginalMarks.Original n m) := Batch (OriginalRows.graph (HardeningPipeline.edges es)) Address.site

structure Group (n : Nat) where
  ticket : Address n
  root : Nat
  body : Nat
  container : Nat

structure PlacementTable (es : OriginalMarks.Original n m) (r : Nat) where
  groups : Vector (Group n) r
  select : Op es → Option (Fin r)

/-- Only ready operations with the group's actual physical ticket are
installed in that group. Outgoing original weights and IDs are unchanged. -/
def PlacementTable.key (table : PlacementTable es r) (op : Op es) : Option (Fin r) :=
  match op.dispatch with
  | .ready => (table.select op).filter (fun j => op.tail == (table.groups.get j).ticket)
  | _ => none

theorem PlacementTable.key_iff (table : PlacementTable es r) {op : Op es} {j : Fin r} :
    table.key op = some j ↔ op.dispatch = .ready ∧ table.select op = some j ∧ op.tail = (table.groups.get j).ticket := by
  cases kind : op.dispatch <;> simp [PlacementTable.key,kind]

private def groupRows (geometry : HardeningPipeline.Geometry es p) (placed : Placement n)
    (group : Group n) (ops : List (Op es)) : List (Row (OriginalRows.graph (HardeningPipeline.edges es)) Address.site group.ticket) :=
  ops.filterMap fun op =>
    if h : op.tail = group.ticket then
      some (Eq.mp (congrArg (Row (OriginalRows.graph (HardeningPipeline.edges es)) Address.site) h)
        (op.row (NativeRoles.table geometry) placed))
    else none

def grouped (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (table : PlacementTable es r) : Fin r → RoleBatch es :=
  let ops := NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table geometry) factor
  let buckets := BusinessIndex.bucketed table.key ops
  fun j =>
    let group := table.groups.get j
    ⟨group.ticket,.ready j.val group.root group.body group.container,groupRows geometry placed group (buckets.get j)⟩

/-- Bucket the role stream once and issue a single ready batch per
allocated group, using the dense index as the once-only identity. -/
def compile (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (table : PlacementTable es r) : RoleRows es :=
  let base := NativeRoles.compile geometry factor placed (fun _ => none)
  {base with batches := base.batches ++ (List.finRange r).map (grouped geometry factor placed table)}

theorem batches_bound (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (table : PlacementTable es r) : (compile geometry factor placed table).batches.length ≤ 64 * m + n + r := by
  unfold compile
  rw [List.length_append,List.length_map,List.length_finRange]
  exact Nat.add_le_add_right (NativeRoles.compile_batches geometry factor placed (fun _ => none)) _

private theorem base_distinct (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (id : Nat) (b : RoleBatch es) (found : b ∈ (NativeRoles.compile geometry factor placed (fun _ => none)).batches) :
    ReadyItems.Distinct id b := by
  change b ∈ (NativeRoles.operations _ _ _).filterMap _ ++ _ at found
  rcases List.mem_append.mp found with ordinary | wake
  · obtain ⟨op,_,registered⟩ := List.mem_filterMap.mp ordinary
    cases kind : op.dispatch with
    | passive | ready => simp [NativeRoles.Operation.batch,kind] at registered
    | direct callback | terminal callback =>
      simp [NativeRoles.Operation.batch,kind] at registered
      subst b
      trivial
  · obtain ⟨w,_,rfl⟩ := List.mem_map.mp wake
    trivial

private theorem list_cut {X : Type*} {xs : List X} {x : X} (seen : x ∈ xs) :
    ∃ before after, xs = before ++ x :: after := by
  induction xs with
  | nil => contradiction
  | cons first rest ih =>
    rcases List.mem_cons.mp seen with rfl | restSeen
    · exact ⟨[],rest,rfl⟩
    · obtain ⟨before,after,cut⟩ := ih restSeen
      exact ⟨first::before,after,congrArg (first::·) cut⟩

/-- A keyed bucket has exactly one batch at its physical once-only ID.
The surrounding named batches cannot consume that ID. -/
def registered (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (table : PlacementTable es r) (j : Fin r) : ReadyItems.Registration (compile geometry factor placed table) := by
  classical
  let build := grouped geometry factor placed table
  let group := table.groups.get j
  let base := (NativeRoles.compile geometry factor placed (fun _ => none)).batches
  let cut := list_cut (List.mem_finRange j)
  let before := Classical.choose cut
  let after := Classical.choose (Classical.choose_spec cut)
  have found : List.finRange r = before ++ j :: after := Classical.choose_spec (Classical.choose_spec cut)
  have nodup := List.nodup_finRange r
  rw [found] at nodup
  have left : j ∉ before := fun present =>
    (List.nodup_append.mp nodup).2.2 j present j (List.mem_cons_self ..) rfl
  have right := (List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1
  refine ⟨build j,j.val,group.root,group.body,group.container,rfl,base ++ before.map build,after.map build,?_,?_,?_⟩
  · change base ++ (List.finRange r).map build = (base ++ before.map build) ++ build j :: after.map build
    rw [found,List.map_append,List.map_cons,List.append_assoc]
  · intro b seen
    rcases List.mem_append.mp seen with fromBase | fromGroups
    · exact base_distinct geometry factor placed j.val b fromBase
    · obtain ⟨i,prev,rfl⟩ := List.mem_map.mp fromGroups
      exact fun same => left ((Fin.ext same : i = j) ▸ prev)
  · intro b seen
    obtain ⟨i,later,rfl⟩ := List.mem_map.mp seen
    exact fun same => right ((Fin.ext same : i = j) ▸ later)

/-- This is the literal scalar row in the single grouped batch, where the
dependent source address still agrees with the operation's original ID. -/
theorem row_installed (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (table : PlacementTable es r) {op : Op es} {j : Fin r}
    (compiled : op ∈ NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table geometry) factor)
    (bucket : table.key op = some j) :
    let atSource := (table.key_iff.mp bucket).2.2
    (Eq.mp (congrArg (Row (OriginalRows.graph (HardeningPipeline.edges es)) Address.site) atSource)
      (op.row (NativeRoles.table geometry) placed)) ∈
      (registered geometry factor placed table j).batch.rows := by
  intro atSource
  change (Eq.mp (congrArg (Row (OriginalRows.graph (HardeningPipeline.edges es)) Address.site) atSource)
      (op.row (NativeRoles.table geometry) placed)) ∈
    groupRows geometry placed (table.groups.get j) _
  apply List.mem_filterMap.mpr
  refine ⟨op,?_,?_⟩
  · rw [BusinessIndex.bucketed_at]
    exact List.mem_filter.mpr ⟨compiled,decide_eq_true bucket⟩
  · simp [atSource]

/-- Every actual callback that observes this group ready gets the
once-only source's original offers, stamped with its actual serial.
An earlier compatible real observer may already have sent them. -/
theorem observed (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (table : PlacementTable es r) (seeds : List Nat) (jobs : List (NativeRootForest.Job (Address n) (Address n)))
    (source : Address n) (j : Fin r) :
    let rows := compile geometry factor placed table
    let item := registered geometry factor placed table j
    ReadyItems.History item (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book := by
  dsimp only
  refine NativeRootReceipts.preserves _ (ReadyItems.History (registered geometry factor placed table j)) seeds jobs
    (fun job _ => ReadyItems.commit job.location.ports _ _) (GraphForest.initial source) ?_
  exact ⟨fun _ h => by contradiction,fun h => by contradiction,fun _ h => by contradiction⟩

/-- A ready batch can open a later root even if the current observer found
the group already consumed. History supplies the earlier real sender at
the same exact retired price. -/
theorem activate_receiver (geometry : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (table : PlacementTable es r) (seeds : List Nat) (jobs : List (NativeRootForest.Job (Address n) (Address n)))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (source : Address n) (j : Fin r)
    (job : NativeRootForest.Job (Address n) (Address n)) (belongs : job ∈ jobs)
    (target : Fire) (head : target.root = job.id) (forward : (table.groups.get j).root < job.id) :
    let rows := compile geometry factor placed table
    let item := registered geometry factor placed table j
    let out := NativeRootForest.run rows seeds jobs (GraphForest.initial source)
    ∀ sample ∈ out.book.samples, ReadyItems.Matching item sample.1 →
      ∀ z, sample.2.bank.done item.batch.ticket = some z →
      ∀ row ∈ item.batch.rows, ∀ scalar, RegisteredReceivers.intended z row = some (target,scalar) →
        ∃ sender, sender.serial ≤ sample.1.serial ∧
          RegisteredReceivers.Archived out.book sender target scalar ∧
          ∃ entered ∈ out.opened, entered.job = job := by
  dsimp only
  intro sample present matching price retired row installed scalar intended
  have history := observed geometry factor placed table seeds jobs source j
  obtain ⟨sender,serial,compatible,sourceSnapshot,sourceSeen,sourceExact,sends⟩ :=
    history.observed sample present matching price retired
  have retained := sends row installed target scalar intended
  obtain ⟨cut,written⟩ := retained
  have senderHome : sender.root = (table.groups.get j).root := compatible.2.1
  have enabled := (GraphActivation.enabled_iff seeds _ job.id).mpr
    (.inr ⟨_,written,head,by change sender.root < job.id; rwa [senderHome]⟩)
  exact ⟨sender,serial,⟨cut,written⟩,NativeRootForest.activated _ seeds jobs ordered
    (GraphForest.initial source) job belongs enabled⟩

end UndirectedSSSP.NativeRoleReady
