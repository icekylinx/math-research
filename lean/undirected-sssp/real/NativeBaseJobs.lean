import NativeBaseWidths
import NativeCopiedBoundary
import NativeCopiedCalibration

/-! Turn the ordinary full-support merge forest into real copied jobs.
A real role is installed only at its own numbered leaf. Receipt and
terminal clones use their shared old base as the passive clock address.
Empty roots and roots containing no real role emit no job. -/

noncomputable section

namespace UndirectedSSSP.NativeBaseJobs

open scoped NNReal
open NativeMergeHierarchy (Tree State)
open NativeBaseCuts (mark family embed)
open NativeRoles (Address Table)
open NativeCopiedRows (Copy)
open NativeOldRegistration (base)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedSolve (Layout)
open ExecutableFrontend (InputEdges SourceMask)
open WindowExhaustion (Sites)
open MarkTree (Site)
open OrderedCuts (Location)
open CompleteNativeGrid (PositiveWidths)

variable {n m k b : Nat} {I : Type*}

private def combine {A : Type*} : Option (Sites A) → Option (Sites A) → Option (Sites A)
  | none, r => r
  | l, none => l
  | some l, some r => some (.children l r)

private def contains {A : Type*} (r : Option (Sites A)) (a : A) : Prop :=
  ∃ h, r = some h ∧ h.Owns a

private theorem combine_mem {A : Type*} (l r : Option (Sites A)) (a : A) :
    contains (combine l r) a ↔ contains l a ∨ contains r a := by
  cases l <;> cases r <;> simp [contains,combine,Sites.Owns]

private def roster {A : Type*} (real : Fin n → Option A) : Tree n I ℝ → Option (Sites A)
  | .leaf x => (real x).map Sites.leaf
  | .join l _ r => combine (roster real l) (roster real r)

private theorem roster_exact {A : Type*} (real : Fin n → Option A) (t : Tree n I ℝ) (a : A) :
    contains (roster real t) a ↔ ∃ u : Site (t.erase mark), real (t.name mark u) = some a := by
  induction t with
  | leaf x =>
    cases value : real x with
    | none =>
      constructor
      · simp [roster,value,contains]
      · rintro ⟨u,found⟩
        cases u
        exact (Option.some_ne_none _ (found.symm.trans value)).elim
    | some z =>
      constructor
      · intro found
        have eq : a = z := by simpa [roster,value,contains,Sites.Owns] using found
        exact ⟨.vertex _,eq ▸ value⟩
      · rintro ⟨u,found⟩
        cases u
        have eq := Option.some.inj (value.symm.trans found)
        simp [roster,value,contains,Sites.Owns,eq]
  | join l _ r il ir =>
    rw [roster,combine_mem,il,ir]
    constructor
    · rintro (⟨u,eq⟩ | ⟨u,eq⟩)
      · exact ⟨.left u,eq⟩
      · exact ⟨.right u,eq⟩
    · rintro ⟨u,eq⟩
      cases u with
      | left v => exact .inl ⟨v,eq⟩
      | right v => exact .inr ⟨v,eq⟩

private theorem base_real {a : Address n} (real : a.role.real = true) : base a = a := by
  obtain ⟨v,r⟩ := a
  cases r <;> first | rfl | contradiction

def real (data : Table n b) (a : Address n) : Bool :=
  a.role.real && (NativeRoles.available (data.get a.site).hard).contains a.role

/-- Decode the leaf's stored integer name. The finite role tag and the
cache determine which old names have actual observation callbacks. -/
def leaf (data : Table n b) (source : Fin n) (name : Fin (8*n)) : Option (Copy n 1) :=
  let a := Address.decode source name
  if a.index = name ∧ real data a = true then some ⟨a,0⟩ else none

private theorem leaf_mem (data : Table n b) (source : Fin n) (name : Fin (8*n)) (a : Copy n 1) :
    leaf data source name = some a ↔ a.role.index = name ∧ real data a.role = true := by
  constructor
  · intro eq
    unfold leaf at eq
    dsimp only at eq
    split at eq
    · rename_i yes
      cases Option.some.inj eq
      exact yes
    · contradiction
  · rintro ⟨rfl,yes⟩
    cases a with
    | mk a i =>
      have zero : i = 0 := Subsingleton.elim ..
      simp [leaf,yes,zero]

private def project {trees : Nat → MarkTree.Tree ℝ} {r : Nat} {tree : MarkTree.Tree ℝ}
    (eq : trees r = tree) (p : Location trees) : Site tree :=
  if home : p.tree = r then (congrArg trees home).trans eq ▸ p.site else MarkTree.root tree

private theorem project_embed (state : State n I ℝ) (r : Fin n) (t : Tree n I ℝ)
    (rd : state.trees.get r = some t) (u : Site (t.erase mark)) :
    project (NativeBaseCuts.family_read state r t rd) (embed state r t rd u) = u := by
  have cancel {x y : MarkTree.Tree ℝ} (h : x = y) (u : Site y) : (h ▸ (h.symm ▸ u : Site x) : Site y) = u := by
    subst y
    rfl
  unfold project embed
  simp only [dite_true]
  exact cancel _ u

private def locate (state : State (8*n) I ℝ) (r : Fin (8*n)) (t : Tree (8*n) I ℝ)
    (rd : state.trees.get r = some t) (a : Copy n 1) : Site (t.erase mark) :=
  project (NativeBaseCuts.family_read state r t rd) ((NativeBaseCuts.table state).get (base a.role).index)

private theorem lookup (data : Table n b) (source : Fin n) (state : State (8*n) I ℝ)
    (valid : NativeMergeHierarchy.Valid state)
    (r : Fin (8*n)) (t : Tree (8*n) I ℝ) (rd : state.trees.get r = some t) (u : Site (t.erase mark))
    (a : Copy n 1) (found : leaf data source (t.name mark u) = some a) : locate state r t rd a = u := by
  obtain ⟨name,isReal⟩ := (leaf_mem data source _ _).mp found
  have canonical := base_real (Bool.and_eq_true_iff.mp isReal).1
  unfold locate
  rw [canonical,name,NativeBaseCuts.get_embed state valid r t rd u]
  exact project_embed state r t rd u

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

abbrev size (q : mask.Quotient) := 8 * q.addresses.size
abbrev state (q : mask.Quotient) (params : Parameters) (ε : ℝ) :=
  NativeBaseForest.build (geometry q params) ε params.guard
abbrev F (q : mask.Quotient) (params : Parameters) (ε : ℝ) :=
  NativeBaseForest.fibers (geometry q params) ε params.guard
abbrev cache (q : mask.Quotient) (params : Parameters) := NativeRoles.table (geometry q params)
abbrev placed (q : mask.Quotient) (params : Parameters) (ε : ℝ) :=
  (F q params ε).placement (fun a => a.role.index.val)

abbrev rootCopy (q : mask.Quotient) : Copy q.addresses.size 1 := ⟨⟨q.source,.hard⟩,0⟩

abbrev Positive (q : mask.Quotient) (params : Parameters) (ε : ℝ) :=
  ∀ r, PositiveWidths (family (state q params ε) r)

private def treeJob (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    (r : Fin (size q)) (t : Tree (size q) (NativeDemandWords.Request q.numerical) ℝ)
    (rd : (state q params ε).trees.get r = some t)
    (handles : Sites (Copy q.addresses.size 1)) (h : roster (leaf (cache q params) q.source) t = some handles) :
    NativeCopiedForest.Job q.addresses.size 1 (size q) := by
  let loc : NativePhysicalCalendar.Addressing (Copy q.addresses.size 1) (Copy q.addresses.size 1) (t.erase mark) :=
    ⟨NativeCopiedRows.ports (cache q params) (placed q params ε) (rootCopy q) r.val
      (fun a => (((cache q params).get a.site).radius : ℝ)),
      fun u => leaf (cache q params) q.source (t.name mark u),locate (state q params ε) r t rd⟩
  have owns (u : Site (t.erase mark)) (a : Copy q.addresses.size 1) (seen : loc.handle u = some a) :
      handles.Owns a := by
    obtain ⟨other,read,inside⟩ := (roster_exact (leaf (cache q params) q.source) t a).mpr ⟨u,seen⟩
    exact Option.some.inj (read.symm.trans h) ▸ inside
  have widths : PositiveWidths (t.erase mark) := NativeBaseCuts.family_read _ r t rd ▸ positive r.val
  let raw : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1) :=
    ⟨t.erase mark,loc,handles,owns,fun _ _ => 0,
      fun _ => CompleteNativeGrid.uniform 0 ⟨0,true⟩ (fun _ => ⟨fun _ => none,fun _ b => b⟩) (t.erase mark) widths⟩
  exact ⟨raw,r,rfl⟩

def rootJob (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    (r : Fin (size q)) : Option (NativeCopiedForest.Job q.addresses.size 1 (size q)) :=
  match rd : (state q params ε).trees.get r with
  | none => none
  | some t => match hh : roster (leaf (cache q params) q.source) t with
    | none => none
    | some handles => some (treeJob q params ε positive r t rd handles hh)

private theorem rootJob_shape (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    (r : Fin (size q)) (j : NativeCopiedForest.Job q.addresses.size 1 (size q)) :
    rootJob q params ε positive r = some j ↔
      ∃ (t : Tree (size q) (NativeDemandWords.Request q.numerical) ℝ) (rd : (state q params ε).trees.get r = some t)
        (handles : Sites (Copy q.addresses.size 1)) (hh : roster (leaf (cache q params) q.source) t = some handles),
        j = treeJob q params ε positive r t rd handles hh := by
  unfold rootJob
  split
  · rename_i rd
    simp [rd]
  · rename_i t rd
    split
    · rename_i hh
      simp [rd,hh]
    · rename_i handles hh
      simp [rd,hh,eq_comm]

def rawLayout (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε) :
    Layout q params 1 (size q) where
  sourceSlot := 0
  placement := placed q params ε
  permits := NativeOldRegistration.permits (F q params ε) ε params.guard (cache q params)
  seeds := [(placed q params ε).root (rootCopy q)]
  jobs := (List.finRange (size q)).filterMap (rootJob q params ε positive)
  templates := by
    intro _ member
    obtain ⟨i,_,built⟩ := List.mem_filterMap.mp member
    obtain ⟨t,rd,handles,hh,rfl⟩ := (rootJob_shape q params ε positive i _).mp built
    exact fun _ => rfl

private theorem raw_positive (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε) :
    ∀ j ∈ (rawLayout q params ε positive).jobs, PositiveWidths j.original.tree := by
  intro j member
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp member
  obtain ⟨t,rd,handles,hh,rfl⟩ := (rootJob_shape q params ε positive i _).mp built
  change PositiveWidths (t.erase mark)
  exact NativeBaseCuts.family_read _ i t rd ▸ positive i.val

def layout (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε) :
    Layout q params 1 (size q) :=
  NativeCopiedCalibration.calibrate (rawLayout q params ε positive) (raw_positive q params ε positive)

theorem widths (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε) :
    Positive q params ε :=
  NativeBaseWidths.positive (geometry q params) (NativeGroupedSolve.positive q) ε ep params.guard

theorem ordered (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε) :
    NativeCopiedAdmission.Ordered (layout q params ε positive) := by
  apply NativeCopiedCalibration.ordered
  apply (List.pairwise_map (f := IndexedRootForest.Job.original)).mpr
  apply (List.pairwise_filterMap (f := rootJob q params ε positive)).mpr
  apply (List.pairwise_lt_finRange (size q)).imp
  intro i j lt x atI y atJ
  obtain ⟨t,rd,h,hh,rfl⟩ := (rootJob_shape q params ε positive i _).mp atI
  obtain ⟨u,rr,k,hk,rfl⟩ := (rootJob_shape q params ε positive j _).mp atJ
  exact lt

/-- Every hard or soft real role on its physical roster is owned and
covered in the actual job at its old base. Passive clones locate the
same old leaf, with their own distinct dense storage addresses. -/
theorem covers (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    (a : Copy q.addresses.size 1) (present : real (cache q params) a.role = true) :
    NativeCopiedAdmission.Covers (layout q params ε positive) a := by
  let st := state q params ε
  have valid : NativeMergeHierarchy.Valid st := NativeMergeHierarchy.build_valid _
  obtain ⟨i,t,rd,u,name,location⟩ := NativeBaseCuts.table_named st valid (base a.role).index
  have canonical := base_real (Bool.and_eq_true_iff.mp present).1
  have found : leaf (cache q params) q.source (t.name mark u) = some a :=
    (leaf_mem _ _ _ _).mpr ⟨(name.trans (congrArg Address.index canonical)).symm,present⟩
  obtain ⟨handles,hh,owns⟩ := (roster_exact (leaf (cache q params) q.source) t a).mpr ⟨u,found⟩
  let job := treeJob q params ε positive i t rd handles hh
  have member : job ∈ (rawLayout q params ε positive).jobs :=
    List.mem_filterMap.mpr ⟨i,List.mem_finRange _,(rootJob_shape q params ε positive i _).mpr ⟨t,rd,handles,hh,rfl⟩⟩
  have home : job.original.id = (placed q params ε).root a := by
    change i.val = ((NativeBaseCuts.table st).get (base a.role).index).tree
    rw [location]
    rfl
  apply NativeCopiedCalibration.covers (rawLayout q params ε positive) _ job member a home owns
  · exact lookup (cache q params) q.source st valid i t rd
  · intro x inside
    obtain ⟨v,read⟩ := (roster_exact (leaf (cache q params) q.source) t x).mp ⟨handles,hh,inside⟩
    change leaf (cache q params) q.source (t.name mark (locate st i t rd x)) = some x
    rw [lookup _ _ st valid i t rd v x read]
    exact read

/-- The source root is the sole preseeded root. Its actual observation
reads the zero at the source's own dense hard slot. -/
theorem source (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters)
    (ε : ℝ) (positive : Positive q params ε) :
    let L := layout q params ε positive
    ∃ x : NativeCopiedAdmission.Seen L (rootCopy q), x.record.2.direct (rootCopy q) = some 0 := by
  let L := layout q params ε positive
  have hard : ((cache q params).get q.source).hard = true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
      params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard
  have allocated : real (cache q params) (rootCopy q).role = true := by
    simp [real,NativeRoles.Role.real,NativeRoles.available,hard]
  have enabled : GraphForest.rootEnabled L.seeds (NativeCopiedAdmission.native L).book
      (L.placement.root (rootCopy q)) = true := (GraphActivation.enabled_iff ..).mpr (.inl (List.mem_singleton_self _))
  obtain ⟨x⟩ := NativeCopiedAdmission.seen L (ordered q params ε positive) (rootCopy q)
    (covers q params ε positive _ allocated) enabled
  exact ⟨x,(NativeCopiedReceipts.source_read compare L).2 _ (x.sampled compare)⟩

theorem job_widths (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive)) : PositiveWidths job.tree := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  exact raw_positive q params ε positive k.val k.property

theorem job_force (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive)) (book : ClosedPhysicalRoot.Book _ _)
    (a : Copy q.addresses.size 1) : job.force book a = NativeCopiedCalibration.roleForce q params a := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  rfl

theorem job_destination (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive)) (a : Copy q.addresses.size 1) :
    job.location.ports.destination (NativeCopiedRows.fire (cache q params) (placed q params ε) a) = a := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  exact Copy.decode_index _ a

private theorem project_test {trees : Nat → MarkTree.Tree ℝ} {i : Nat} {t : MarkTree.Tree ℝ}
    (eq : trees i = t) (fee : ℝ) (a b : Location trees) (ha : a.tree = i) (hb : b.tree = i) :
    NativeOldRegistration.localTest fee (project eq a) (project eq b) = NativeOldRegistration.test fee a b := by
  obtain ⟨j,x⟩ := a
  obtain ⟨k,y⟩ := b
  change j = i at ha
  change k = i at hb
  subst j k
  subst t
  simp [project,NativeOldRegistration.test]

/-- The actual job uses the old DFS pointers for both leaves of a
same-root barrier comparison. This also applies to a clone's passive
clock address. -/
theorem clock_test (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive)) (a b : Copy q.addresses.size 1)
    (ha : (placed q params ε).root a = job.id) (hb : (placed q params ε).root b = job.id) (fee : ℝ) :
    NativeOldRegistration.localTest fee (job.location.address a) (job.location.address b) =
      NativeOldRegistration.test fee ((F q params ε).location (base a.role) 0)
        ((F q params ε).location (base b.role) 0) := by
  obtain ⟨calibrated,calIn,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp calIn
  have actual := j.property
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp actual
  obtain ⟨t,rd,handles,hh,eq⟩ := (rootJob_shape q params ε positive i _).mp built
  have home : j.val.original.id = i.val := congrArg (fun z => z.original.id) eq
  change NativeOldRegistration.localTest fee (j.val.original.location.address a) (j.val.original.location.address b) = _
  rw [eq]
  exact project_test (NativeBaseCuts.family_read _ i t rd) fee _ _ (ha.trans home) (hb.trans home)

theorem address_inverse (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive))
    (pos : Site job.tree) (a : Copy q.addresses.size 1) (found : job.location.handle pos = some a) :
    job.location.address a = pos := by
  obtain ⟨calibrated,calIn,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp calIn
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp j.property
  obtain ⟨t,rd,handles,hh,eq⟩ := (rootJob_shape q params ε positive i _).mp built
  have inverse : ∀ (v : Site j.val.original.tree) x, j.val.original.location.handle v = some x →
      j.val.original.location.address x = v := by
    rw [eq]
    exact lookup (cache q params) q.source (state q params ε) (NativeMergeHierarchy.build_valid _) i t rd
  exact inverse pos a found

/-- Static job ports used by the passive closure with native-radius
memory. The dense clock decoder and original ticket root are retained. -/
theorem job_ports (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive)) :
    job.location.ports = NativeCopiedRows.ports (cache q params) (placed q params ε) (rootCopy q)
      job.id (fun a => (((cache q params).get a.site).radius : ℝ)) := by
  obtain ⟨calibrated,calIn,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp calIn
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp j.property
  obtain ⟨t,rd,handles,hh,eq⟩ := (rootJob_shape q params ε positive i _).mp built
  have old : j.val.original.location.ports = NativeCopiedRows.ports (cache q params) (placed q params ε)
      (rootCopy q) j.val.original.id (fun a => (((cache q params).get a.site).radius : ℝ)) := by
    rw [eq]
    rfl
  exact congrArg (fun p : ClosedPhysicalRoot.Ports (Copy q.addresses.size 1) (Copy q.addresses.size 1) =>
    {p with destination := fun f => Copy.decode (rootCopy q) f.address}) old

theorem occupied_role (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive)) :
    ∃ a : Copy q.addresses.size 1, real (cache q params) a.role = true ∧
      job.id = (placed q params ε).root a := by
  obtain ⟨calibrated,calIn,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp calIn
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp j.property
  obtain ⟨t,rd,handles,hh,eq⟩ := (rootJob_shape q params ε positive i _).mp built
  obtain ⟨a,owns⟩ := ArchiveRoot.occupied handles
  obtain ⟨v,atSite⟩ := (roster_exact (leaf (cache q params) q.source) t a).mp ⟨_,hh,owns⟩
  obtain ⟨name,isReal⟩ := (leaf_mem _ _ _ _).mp atSite
  refine ⟨a,isReal,?_⟩
  change j.val.original.id = ((NativeBaseCuts.table (state q params ε)).get (base a.role).index).tree
  rw [eq,base_real (Bool.and_eq_true_iff.mp isReal).1,name,NativeBaseCuts.get_embed (state q params ε) (NativeMergeHierarchy.build_valid _) i t rd v]
  rfl

private theorem project_injective {trees : Nat → MarkTree.Tree ℝ} {r : Nat} {tree : MarkTree.Tree ℝ}
    (eq : trees r = tree) (a b : Location trees) (ha : a.tree = r) (hb : b.tree = r)
    (same : project eq a = project eq b) : a = b := by
  obtain ⟨j,u⟩ := a
  obtain ⟨k,v⟩ := b
  change j = r at ha
  change k = r at hb
  subst j k tree
  have h : u = v := by simpa [project] using same
  cases h
  rfl

/-- Two old bases in this job share a represented leaf exactly when
they have the same dense old name. Alias roles can use the same leaf. -/
theorem address_eq_base (q : mask.Quotient) (params : Parameters) (ε : ℝ) (positive : Positive q params ε)
    {job : NativeRootForest.Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (member : job ∈ NativeCopiedAdmission.jobs (layout q params ε positive)) (a b : Copy q.addresses.size 1)
    (first : (placed q params ε).root a = job.id) (second : (placed q params ε).root b = job.id) :
    job.location.address a = job.location.address b ↔ base a.role = base b.role := by
  obtain ⟨calibrated,calIn,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp calIn
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp j.property
  obtain ⟨t,rd,handles,hh,eq⟩ := (rootJob_shape q params ε positive i _).mp built
  change j.val.original.location.address a = j.val.original.location.address b ↔ _
  change (placed q params ε).root a = j.val.original.id at first
  change (placed q params ε).root b = j.val.original.id at second
  rw [eq] at first second ⊢
  constructor
  · intro same
    let st := state q params ε
    have sameAt := project_injective (NativeBaseCuts.family_read st i t rd) _ _ first second same
    exact Address.index_injective (NativeBaseCuts.table_injective st (NativeMergeHierarchy.build_valid _) sameAt)
  · intro same
    change project (NativeBaseCuts.family_read (state q params ε) i t rd) ((NativeBaseCuts.table _).get (base a.role).index) =
      project (NativeBaseCuts.family_read (state q params ε) i t rd) ((NativeBaseCuts.table _).get (base b.role).index)
    rw [same]

/-- The native entry point on every input source quotient. All vertices may
keep the hard/soft designations of the supplied paper parameters. -/
def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (ε : ℝ) (ep : 0 < ε)
    (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  let q := (ExecutableFrontend.sourceMask es s).quotient
  NativeCopiedSolve.finish compare (layout q params ε (widths q params ε ep))

end UndirectedSSSP.NativeBaseJobs
