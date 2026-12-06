import ReferenceOwnerCoverage
import RadialWidePeak

/-! Store each scaled coarse dictionary name once. The original input
ledger uses the original numbered support edge, with all parallel IDs and
different owner requests still distinct. -/

noncomputable section

namespace UndirectedSSSP.ReferenceDetourLedger

open scoped NNReal
open OriginalOutput (OriginalWalk Incident)
open ReferenceDetours (Batch Pivot Host FullId)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

abbrev Address {out : Result} (batch : Batch out) :=
  Fin (DictionaryRun.count batch.keys*(DictionaryRun.top batch.keys+1))

/-- Cache the final dictionary snapshot once for every submitted request
address. The address space is the one used by the checked dictionary. -/
def addresses {out : Result} (batch : Batch out) : Vector (Address batch) batch.count :=
  let G := batch.keys
  let final := CoarseDictionary.final G
  Vector.ofFn fun i => DictionaryRun.index G
    (DictionaryRun.bandId G i,⟨min (DictionaryRun.requestLevel G final.ids i) (DictionaryRun.top G),
      Nat.lt_succ_of_le (Nat.min_le_right ..)⟩)

theorem address_read {out : Result} (batch : Batch out) (i : Fin batch.count) :
    (addresses batch).get i=CoarseDictionary.address batch.keys i := Vector.getElem_ofFn i.isLt

/-- Only an occupied address performs a real multiplication. Every job
naming this address reads its cached scaled value. -/
def scaled {out : Result} (batch : Batch out) (key : Vector (Address batch) batch.count) :
    Vector (Option ℝ≥0) (DictionaryRun.count batch.keys*(DictionaryRun.top batch.keys+1)) :=
  let edges := batch.keys.edges
  let pay := ReferenceDetours.multiplier batch
  let names := SupportNames.table (fun j => (edges.get j).weight) key.get
  names.map (fun token => token.map (fun j => pay*(edges.get j).weight))

def jobValues {out : Result} (batch : Batch out) : Vector ℝ≥0 batch.count :=
  let key := addresses batch
  let paid := scaled batch key
  Vector.ofFn fun i => (paid.get (key.get i)).getD 0

theorem job_value {out : Result} (batch : Batch out) (i : Fin batch.count) :
    (jobValues batch).get i=ReferenceDetours.detour batch i := by
  have names : (addresses batch).get=CoarseDictionary.address batch.keys := funext (address_read batch)
  have found := (CoarseDictionary.name_spec batch.keys i).1
  have read : (jobValues batch).get i=((scaled batch (addresses batch)).get ((addresses batch).get i)).getD 0 :=
    Vector.getElem_ofFn i.isLt
  rw [read]
  have atKey :
      (scaled batch (addresses batch)).get ((addresses batch).get i) =
        ((SupportNames.table (fun j => (batch.keys.edges.get j).weight) (addresses batch).get).get
          ((addresses batch).get i)).map
            (fun j => ReferenceDetours.multiplier batch*(batch.keys.edges.get j).weight) :=
    Vector.getElem_map _ ((addresses batch).get i).isLt
  rw [atKey,names]
  change (Option.map _ ((CoarseDictionary.table batch.keys).get (CoarseDictionary.address batch.keys i))).getD 0=_
  rw [found]
  rfl

private def origin {out : Result} (entries : Vector (HostReference.Row out.reference.index) out.reference.rows.length)
    (job : ReferenceDetours.Request out) : Option (Fin m) :=
  match (entries.get job.id).origin with
  | .oldSpoke _ _ => none
  | .support op => some op.id

/-- Reattach the dictionary jobs to the original edge number in their
literal support row. Multiple role operations can share this number. -/
def originalKey {out : Result} (batch : Batch out) : Vector (Option (Fin batch.count)) m :=
  let entries := out.reference.entries
  let jobs := batch.jobs
  (List.finRange batch.count).foldr (fun j table =>
    match origin entries (jobs.get j) with
    | none => table
    | some id => table.set id.val (some j) id.isLt) (Vector.replicate m none)

private theorem original_read {out : Result} (batch : Batch out) (id : Fin m) :
    (originalKey batch).get id=(List.finRange batch.count).find?
      (fun j => origin out.reference.entries (batch.jobs.get j)==some id) := by
  unfold originalKey
  generalize (List.finRange batch.count)=jobs
  induction jobs with
  | nil => exact Vector.getElem_replicate id.isLt
  | cons j rest ih =>
    simp only [List.foldr_cons,List.find?_cons]
    cases read : origin out.reference.entries (batch.jobs.get j) with
    | none => simpa [read] using ih
    | some e =>
      by_cases same : e=id
      · subst e
        simp only [beq_self_eq_true]
        exact Vector.getElem_set_self _
      · have neq : (some e : Option (Fin m))≠some id := fun eq => same (Option.some.inj eq)
        simp only [beq_eq_false_iff_ne.mpr neq]
        exact (Vector.getElem_set_ne _ _ (fun eq => same (Fin.ext eq))).trans ih

theorem original_origin {out : Result} (batch : Batch out) (id : Fin m) {job : Fin batch.count}
    (found : (originalKey batch).get id=some job) :
    ∃ op, (out.reference.entries.get (batch.jobs.get job).id).origin=.support op ∧ op.id=id := by
  rw [original_read] at found
  have related := List.find?_some found
  cases shape : (out.reference.entries.get (batch.jobs.get job).id).origin with
  | support op =>
    exact ⟨op,rfl,by simpa [origin,shape] using related⟩
  | oldSpoke host target =>
    simp [origin,shape] at related

theorem original_present {out : Result} (batch : Batch out) (id : Fin m) {job : Fin batch.count}
    {op} (named : (out.reference.entries.get (batch.jobs.get job).id).origin=.support op) (eq : op.id=id) :
    ∃ j, (originalKey batch).get id=some j := by
  cases read : (originalKey batch).get id with
  | some i => exact ⟨i,rfl⟩
  | none =>
    rw [original_read,List.find?_eq_none] at read
    have no := read job (List.mem_finRange job)
    simp [origin,named,eq] at no

/-- Every numbered original consultation reads the scaled name in its
native support row, and same-owner rows can use the empty detour. -/
def detours {out : Result} (batch : Batch out) : Vector ℝ≥0 m :=
  let key := originalKey batch
  let names := jobValues batch
  Vector.ofFn fun i => ((key.get i).map names.get).getD 0

theorem detour_read {out : Result} (batch : Batch out) (id : Fin m) {j : Fin batch.count}
    (found : (originalKey batch).get id=some j) :
    (detours batch).get id=ReferenceDetours.detour batch j := by
  have read : (detours batch).get id=(((originalKey batch).get id).map (jobValues batch).get).getD 0 :=
    Vector.getElem_ofFn id.isLt
  rw [read,found]
  exact job_value batch j

private theorem forward_operation {a : Nat} (edges : NativeRoles.Edges n m) (cache : NativeRoles.Table n a)
    (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y) :
    ∃ op∈NativeRoles.directed edges cache factor i x y inc,
      op.id=i ∧ op.tail.site=x ∧ op.head.site=y := by
  let start : NativeRoles.Source n := ⟨.entry,.passive⟩
  let body : NativeRoles.Target := ⟨.receipt,.write .receipt⟩
  let regular : NativeRoles.Target := ⟨.entry,.write .receipt⟩
  let hard : NativeRoles.Target := ⟨.hard,.write .direct⟩
  let sourceHard : NativeRoles.Source n := ⟨.hard,.direct ⟨x,.hard⟩⟩
  let sourceSoft : NativeRoles.Source n := ⟨.late,.direct ⟨x,.late⟩⟩
  unfold NativeRoles.directed
  split
  · refine ⟨NativeRoles.attach edges i x y inc start body,List.mem_append_left _ ?_,rfl,rfl,rfl⟩
    exact List.mem_cons_self
  · cases hx : (cache.get x).hard <;> cases hy : (cache.get y).hard
    · refine ⟨NativeRoles.attach edges i x y inc sourceSoft regular,?_,rfl,rfl,rfl⟩
      simp only [NativeRoles.externalSources,hx,ite_eq_right Bool.false_ne_true]
      exact List.mem_cons_self
    · refine ⟨NativeRoles.attach edges i x y inc sourceSoft hard,?_,rfl,rfl,rfl⟩
      simp only [NativeRoles.externalSources,hx,ite_eq_right Bool.false_ne_true]
      exact List.mem_cons_self
    · refine ⟨NativeRoles.attach edges i x y inc sourceHard regular,?_,rfl,rfl,rfl⟩
      simp only [NativeRoles.externalSources,hx,ite_true]
      exact List.mem_cons_self
    · refine ⟨NativeRoles.attach edges i x y inc sourceHard hard,?_,rfl,rfl,rfl⟩
      simp only [NativeRoles.externalSources,hx,ite_true]
      exact List.mem_cons_self

private theorem chosen_arms (out : Result) (positive : ∀ i,0<(es i).cost)
    (j : Fin (ReferenceOwners.compileDetours out positive).count) :
    let r := (ReferenceOwners.compileDetours out positive).jobs.get j
    ReferenceOwners.arms out (out.reference.edges.get r.id).left=some r.left ∧
    ReferenceOwners.arms out (out.reference.edges.get r.id).right=some r.right := by
  let batch := ReferenceOwners.compileDetours out positive
  let r := batch.jobs.get j
  have member : r∈ReferenceDetours.requests out (ReferenceOwners.arms out) :=
    List.getElem_mem j.isLt
  obtain ⟨i,_,reg⟩ := List.mem_filterMap.mp member
  unfold ReferenceDetours.register at reg
  split at reg <;> try contradiction
  rename_i a b ha hb
  split at reg <;> try contradiction
  have exactRow := Option.some.inj reg
  change ReferenceOwners.arms out (out.reference.edges.get r.id).left=some r.left ∧
    ReferenceOwners.arms out (out.reference.edges.get r.id).right=some r.right
  rw [←exactRow]
  exact ⟨ha,hb⟩

private theorem full_index (ref : HostReference.Reference g) {row : HostReference.Row ref.index}
    (member : row∈ref.rows) : ∃ i : Fin ref.rows.length, ref.entries.get i=row := by
  obtain ⟨i,bound,read⟩ := List.mem_iff_getElem.mp member
  exact ⟨⟨i,bound⟩,read⟩

private theorem original_endpoints (edges : NativeRoles.Edges n m) (i : Fin m)
    {x y : Fin n} {w : ℝ≥0} (inc : Incident (OriginalRows.graph edges) i x w y) :
    ((edges.get i).left=x ∧ (edges.get i).right=y)∨((edges.get i).left=y ∧ (edges.get i).right=x) := by
  obtain ⟨row,read,_,ends⟩ := inc
  have eq : edges.get i=row := Option.some.inj read
  rwa [eq]

theorem same_numbered_endpoints (edges : NativeRoles.Edges n m) (i : Fin m)
    {x y a b : Fin n} {w t : ℝ≥0}
    (orig : Incident (OriginalRows.graph edges) i x w y)
    (copy : Incident (OriginalRows.graph edges) i a t b) :
    (a=x ∧ b=y)∨(a=y ∧ b=x) := by
  have first := original_endpoints edges i orig
  have second := original_endpoints edges i copy
  rcases first with ⟨x0,y0⟩ | ⟨y0,x0⟩ <;> rcases second with ⟨a0,b0⟩ | ⟨b0,a0⟩
  · exact .inl ⟨a0.symm.trans x0,b0.symm.trans y0⟩
  · exact .inr ⟨a0.symm.trans y0,b0.symm.trans x0⟩
  · exact .inr ⟨a0.symm.trans y0,b0.symm.trans x0⟩
  · exact .inl ⟨a0.symm.trans x0,b0.symm.trans y0⟩

private theorem support_data (factor : ℝ≥0)
    (inc : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true) :
    let ref := HostReference.compile g factor inc
    ∀ i : Fin ref.rows.length, ∀ op,
      (ref.entries.get i).origin=.support op →
      HostReference.site ref.index (ref.edges.get i).left=((NativeRoles.table g).get op.tail.site).host ∧
      HostReference.site ref.index (ref.edges.get i).right=((NativeRoles.table g).get op.head.site).host ∧
      (ref.edges.get i).weight=((NativeRoles.table g).get op.tail.site).radius+((HardeningPipeline.edges es).get op.id).weight+
        ((NativeRoles.table g).get op.head.site).radius := by
  intro ref i op originEq
  let row := ref.entries.get i
  have present : row∈ref.rows := List.getElem_mem i.isLt
  have atEdge : ref.edges.get i=row.edge := ref.edge_at i
  rw [atEdge]
  change HostReference.site ref.index row.left=((NativeRoles.table g).get op.tail.site).host ∧
    HostReference.site ref.index row.right=((NativeRoles.table g).get op.head.site).host ∧
    row.price=((NativeRoles.table g).get op.tail.site).radius+((HardeningPipeline.edges es).get op.id).weight+
        ((NativeRoles.table g).get op.head.site).radius
  rcases List.mem_append.mp present with support | spoke
  · obtain ⟨old,registered,picked⟩ := List.mem_filterMap.mp support
    change HostReference.support ref.index (NativeRoles.table g) rfl old=some row at picked
    simp only [HostReference.support] at picked
    split at picked <;> try contradiction
    rename_i different
    have actualRow := Option.some.inj picked
    have opEq : old=op := HostReference.Origin.support.inj ((congrArg HostReference.Row.origin actualRow).trans originEq)
    subst op
    rw [←actualRow]
    exact ⟨HostReference.site_address _ _ (NativeRoles.host_sound g old.tail.site).1,
      HostReference.site_address _ _ (NativeRoles.host_sound g old.head.site).1,rfl⟩
  · obtain ⟨slot,_,picked⟩ := List.mem_filterMap.mp spoke
    change HostReference.spoke ref.index (HostReference.oldHosts g) rfl inc slot=some row at picked
    simp only [HostReference.spoke] at picked
    split at picked <;> try contradiction
    have actualRow := Option.some.inj picked
    have impossible := (congrArg HostReference.Row.origin actualRow).trans originEq
    contradiction

/-- A physical hard site reads the unique actual pivot of its component.
Only hard-site values are consulted by the radial envelope. -/
def owner (out : Result) : Fin n → Fin n :=
  let actual := ReferenceOwnerCoverage.arm out
  let pivot := ReferenceDetours.pivotSites out
  fun x => if hard : g.stage.hard.get x=true then
    pivot.get (actual (HostReference.address out.reference.index x hard)).owner
  else x

theorem owner_hard (out : Result) (h : Host out) :
    owner out (HostReference.site out.reference.index h)=
      (ReferenceDetours.pivotSites out).get (ReferenceOwnerCoverage.arm out h).owner := by
  simp only [owner,dite_eq_left (HostReference.site_hard out.reference.index h)]
  exact congrArg (fun j => (ReferenceDetours.pivotSites out).get (ReferenceOwnerCoverage.arm out j).owner)
    (HostReference.address_site out.reference.index h)

/-- Endpoints and support price of a full row, recovered from its
literal numbered operation rather than from a later representative. -/
theorem support_data_of_ref (ref : HostReference.Reference g) (factor : ℝ≥0)
    (inc : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (same : ref=HostReference.compile g factor inc)
    (i : Fin ref.rows.length) {op} (tagged : (ref.entries.get i).origin=.support op) :
    HostReference.site ref.index (ref.edges.get i).left=((NativeRoles.table g).get op.tail.site).host ∧
      HostReference.site ref.index (ref.edges.get i).right=((NativeRoles.table g).get op.head.site).host ∧
      (ref.edges.get i).weight=((NativeRoles.table g).get op.tail.site).radius+((HardeningPipeline.edges es).get op.id).weight+
        ((NativeRoles.table g).get op.head.site).radius := by
  subst ref
  exact support_data factor inc i op tagged

private theorem support_ends_of_ref (ref : HostReference.Reference g) (factor : ℝ≥0)
    (inc : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (same : ref=HostReference.compile g factor inc)
    (i : Fin ref.rows.length) {op} (tagged : (ref.entries.get i).origin=.support op) :
    HostReference.site ref.index (ref.edges.get i).left=((NativeRoles.table g).get op.tail.site).host ∧
      HostReference.site ref.index (ref.edges.get i).right=((NativeRoles.table g).get op.head.site).host := by
  have proved := support_data_of_ref ref factor inc same i tagged
  exact ⟨proved.1,proved.2.1⟩

private theorem endpoint_owner (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included) (i : FullId out)
    {op} (tagged : (out.reference.entries.get i).origin=.support op) :
    owner out ((NativeRoles.table g).get op.tail.site).host=
      (ReferenceDetours.pivotSites out).get (ReferenceOwnerCoverage.arm out (out.reference.edges.get i).left).owner ∧
    owner out ((NativeRoles.table g).get op.head.site).host=
      (ReferenceDetours.pivotSites out).get (ReferenceOwnerCoverage.arm out (out.reference.edges.get i).right).owner := by
  have ends : HostReference.site out.reference.index (out.reference.edges.get i).left=
        ((NativeRoles.table g).get op.tail.site).host ∧
      HostReference.site out.reference.index (out.reference.edges.get i).right=
        ((NativeRoles.table g).get op.head.site).host :=
    support_ends_of_ref out.reference factor included same i tagged
  exact ⟨ends.1 ▸ owner_hard out _,ends.2 ▸ owner_hard out _⟩

theorem native_support (ref : HostReference.Reference g) (factor : ℝ≥0)
    (inc : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (same : ref=HostReference.compile g factor inc) (id : Fin m) (x y : Fin n) (w : ℝ≥0)
    (original : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (different : ((NativeRoles.table g).get x).host≠((NativeRoles.table g).get y).host) :
    ∃ i : Fin ref.rows.length, ∃ op,
      (ref.entries.get i).origin=.support op ∧ op.id=id ∧ op.tail.site=x ∧ op.head.site=y := by
  subst ref
  let ref := HostReference.compile g factor inc
  let edges := HardeningPipeline.edges es
  let cache := NativeRoles.table g
  have cost : (edges.get id).weight=w := by
    obtain ⟨e,read,weight,_⟩ := original
    exact (congrArg OriginalOutput.Edge.weight (Option.some.inj read)).trans weight
  have fire : Incident (OriginalRows.graph edges) id x (edges.get id).weight y := cost.symm ▸ original
  obtain ⟨op,member,opId,src,dst⟩ := forward_operation edges cache factor id x y fire
  have known := NativeRoles.directed_mem_operations cache factor id fire member
  have sep : (cache.get op.tail.site).host≠(cache.get op.head.site).host := by
    rw [src,dst]
    exact different
  obtain ⟨row,read,origin,_,_,_⟩ := HostReference.support_present ref.index cache rfl op sep
  have kept : row∈ref.rows := by
    exact List.mem_append.mpr (.inl (List.mem_filterMap.mpr ⟨op,known,read⟩))
  obtain ⟨id,held⟩ := full_index ref kept
  exact ⟨id,op,held.symm ▸ origin,opId,src,dst⟩

theorem differing_owner_registered (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost)
    (id : Fin m) {x y : Fin n} {w : ℝ≥0}
    (original : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (different : owner out ((NativeRoles.table g).get x).host≠owner out ((NativeRoles.table g).get y).host) :
    ∃ j, (originalKey (ReferenceOwners.compileDetours out positive)).get id=some j := by
  let cache := NativeRoles.table g
  have sep : (cache.get x).host≠(cache.get y).host := fun eq => different (congrArg (owner out) eq)
  obtain ⟨i,op,origin,opId,src,dst⟩ := native_support out.reference factor included same id x y w original sep
  obtain ⟨left,right⟩ := endpoint_owner out factor same i origin
  rw [src] at left
  rw [dst] at right
  have distinct : (ReferenceOwnerCoverage.arm out (out.reference.edges.get i).left).owner≠
      (ReferenceOwnerCoverage.arm out (out.reference.edges.get i).right).owner := by
    intro equal
    exact different ((left.trans (congrArg (ReferenceDetours.pivotSites out).get equal)).trans right.symm)
  obtain ⟨j,job,_,_⟩ := ReferenceOwnerCoverage.crossing_registered out positive i distinct
  exact original_present (ReferenceOwners.compileDetours out positive) id (job.symm ▸ origin) opId


private theorem selected_job_owners (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost)
    (id : Fin m) {j : Fin (ReferenceOwners.compileDetours out positive).count}
    (found : (originalKey (ReferenceOwners.compileDetours out positive)).get id=some j) :
    let r := (ReferenceOwners.compileDetours out positive).jobs.get j
    ∃ op : NativeRoles.Operation (HardeningPipeline.edges es), op.id=id ∧
      owner out ((NativeRoles.table g).get op.tail.site).host=
        (ReferenceDetours.pivotSites out).get r.left.owner ∧
      owner out ((NativeRoles.table g).get op.head.site).host=
        (ReferenceDetours.pivotSites out).get r.right.owner := by
  let batch := ReferenceOwners.compileDetours out positive
  let r := batch.jobs.get j
  obtain ⟨op,tagged,opId⟩ := original_origin batch id found
  obtain ⟨left,right⟩ := endpoint_owner out factor same r.id tagged
  obtain ⟨rleft,rright⟩ := chosen_arms out positive j
  change ReferenceOwners.arms out (out.reference.edges.get r.id).left=some r.left at rleft
  change ReferenceOwners.arms out (out.reference.edges.get r.id).right=some r.right at rright
  rw [ReferenceOwnerCoverage.read_arm] at rleft rright
  have leftEq := congrArg ReferenceDetours.Arm.owner (Option.some.inj rleft)
  have rightEq := congrArg ReferenceDetours.Arm.owner (Option.some.inj rright)
  rw [leftEq] at left
  rw [rightEq] at right
  exact ⟨op,opId,left,right⟩

private theorem selected_job_walk (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost)
    (id : Fin m) {j : Fin (ReferenceOwners.compileDetours out positive).count}
    (found : (originalKey (ReferenceOwners.compileDetours out positive)).get id=some j) :
    ∃ op : NativeRoles.Operation (HardeningPipeline.edges es), op.id=id ∧
      ∃ w, OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
        (owner out ((NativeRoles.table g).get op.tail.site).host)
        (owner out ((NativeRoles.table g).get op.head.site).host) w ∧
        w≤(detours (ReferenceOwners.compileDetours out positive)).get id := by
  let batch := ReferenceOwners.compileDetours out positive
  let r := batch.jobs.get j
  obtain ⟨op,opId,left,right⟩ := selected_job_owners out factor same positive id found
  obtain ⟨w,path,short⟩ := ReferenceDetours.detour_physical batch j
  rw [batch.exactRow] at path
  change OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
    ((ReferenceDetours.pivotSites out).get r.left.owner) ((ReferenceDetours.pivotSites out).get r.right.owner) w at path
  refine ⟨op,opId,w,?_,?_⟩
  · rwa [left,right]
  · rwa [detour_read batch id found]

/-- A literal original row within one recovered owner has detour value
zero. No coarse multiplication or dictionary request is used for it. -/
theorem same_owner_zero (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost)
    (id : Fin m) {x y : Fin n} {w : ℝ≥0}
    (inc : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (sameOwner : owner out ((NativeRoles.table g).get x).host=owner out ((NativeRoles.table g).get y).host) :
    (detours (ReferenceOwners.compileDetours out positive)).get id=0 := by
  let batch := ReferenceOwners.compileDetours out positive
  have read : (detours batch).get id=(((originalKey batch).get id).map (jobValues batch).get).getD 0 :=
    Vector.getElem_ofFn id.isLt
  rw [read]
  cases key : (originalKey batch).get id with
  | none => rfl
  | some j =>
    obtain ⟨op,opId,left,right⟩ := selected_job_owners out factor same positive id key
    have source := op.original
    rw [opId] at source
    have actual : owner out ((NativeRoles.table g).get op.tail.site).host=
        owner out ((NativeRoles.table g).get op.head.site).host := by
      rcases same_numbered_endpoints _ id inc source with ⟨first,last⟩ | ⟨first,last⟩
      · rw [first,last]; exact sameOwner
      · rw [first,last]; exact sameOwner.symm
    have points := (left.symm.trans actual).trans right
    have nodup : out.selection.pivots.Nodup := by
      rw [out.selection_exact]
      exact ReferencePivots.nodes_nodup _ _
    have clash := Fin.ext (nodup.getElem_inj_iff.mp points)
    exact ((batch.jobs.get j).distinct clash).elim

/-- The original numbered detour vector pays a real walk for every input
row, hence also for the precise rows that pass any radial cutoff. -/
theorem native_paid (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost)
    (params : NativeRadialEnvelope.Parameters) :
    RadialWidePeak.PivotDetours g params (detours (ReferenceOwners.compileDetours out positive)) (owner out) := by
  intro id x y w inc cutoff
  change ∃ paid, OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
    (owner out ((NativeRoles.table g).get x).host) (owner out ((NativeRoles.table g).get y).host) paid ∧
    paid≤(detours (ReferenceOwners.compileDetours out positive)).get id
  by_cases sameOwner : owner out ((NativeRoles.table g).get x).host=owner out ((NativeRoles.table g).get y).host
  · exact ⟨0,sameOwner ▸ OriginalOutput.Walk.nil,zero_le⟩
  · obtain ⟨j,found⟩ := differing_owner_registered out factor same positive id inc sameOwner
    obtain ⟨op,opId,paid,path,short⟩ := selected_job_walk out factor same positive id found
    refine ⟨paid,?_,short⟩
    have source := op.original
    rw [opId] at source
    rcases same_numbered_endpoints _ id inc source with ⟨first,last⟩ | ⟨first,last⟩
    · exact first ▸ last ▸ path
    · exact first ▸ last ▸ HostReference.reverse_walk path

theorem compiled_paid (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0)
    (positive : ∀ i,0<(es i).cost) (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (connected : TruncatedPrim.Connected (TruncatedPrim.tagged es)) (params : NativeRadialEnvelope.Parameters) :
    let out := ReferencePivots.compile g factor positive included connected
    RadialWidePeak.PivotDetours g params (detours (ReferenceOwners.compileDetours out positive)) (owner out) :=
  native_paid _ factor rfl positive params

end UndirectedSSSP.ReferenceDetourLedger
