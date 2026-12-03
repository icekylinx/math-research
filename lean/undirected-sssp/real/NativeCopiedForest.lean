import NativeCopiedRows
import NativePatchedForestCost

/-! Install the real copied writer rows and their finite addresses in the
measured patched forest. Every callback keeps both coordinates of a
physical role, including the old-base copy. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedForest

open scoped NNReal
open NativeRoles (Edges Table)
open NativeCopiedRows (Copy Placement Registered)
open PhysicalBusiness (GraphRows)
open ClosedPhysicalRoot (Ports Book)
open IndexedRootForest (RegisteredRows RoutedArchive)

variable {n m c b r : Nat}

abbrev Rows (edges : Edges n m) := GraphRows (OriginalRows.graph edges) (@Copy.site n c)
abbrev RolePorts (n c : Nat) := Ports (Copy n c) (Copy n c)
abbrev Job (n c r : Nat) := IndexedRootForest.Job (Copy n c) (Copy n c) r

/-- Dense addresses are the original role's index followed by its
retained copy slot. -/
def addressing (fallback : Copy n c) : IndexedPassiveRetirement.Addressing (Copy n c) (8*n*c) :=
  ⟨Copy.index,fun i => Copy.decode fallback i.val,Copy.decode_index fallback⟩

def rootTable (fallback : Copy n c) (placement : Placement n c) : Vector Nat (8*n*c) :=
  Vector.ofFn fun i => placement.root (Copy.decode fallback i.val)

@[simp] theorem rootTable_read (fallback : Copy n c) (placement : Placement n c) (a : Copy n c) :
    (rootTable fallback placement).get a.index = placement.root a := by
  unfold rootTable
  rw [show (Vector.ofFn fun i : Fin (8*n*c) => placement.root (Copy.decode fallback i.val)).get a.index =
    placement.root (Copy.decode fallback a.index) from Vector.getElem_ofFn a.index.isLt]
  rw [Copy.decode_index]

theorem registered (edges : Edges n m) (fallback : Copy n c)
    (cache : Table n b) (factor : ℝ≥0) (placement : Placement n c) (allowed : Registered edges c → Bool) :
    RegisteredRows (rootTable fallback placement) (NativeCopiedRows.compiled cache factor placement allowed) := by
  intro batch present row member target written
  obtain ⟨a,rfl⟩ := NativeCopiedRows.targets_actual cache factor placement allowed
    batch present row member target written
  exact ⟨a.index,rfl,rootTable_read fallback placement a⟩

def Templates (cache : Table n b) (placement : Placement n c) (ports : RolePorts n c) : Prop :=
  ∀ a, ports.template a = NativeCopiedRows.fire cache placement a

theorem templates_ports (cache : Table n b) (placement : Placement n c)
    (fallback : Copy n c) (root : Nat) (bottom : Copy n c → ℝ) :
    Templates cache placement (NativeCopiedRows.ports cache placement fallback root bottom) :=
  fun _ => rfl

/-- The physical table and ready registration are allocated once for the
actual copied writer rows. -/
structure Shared (cache : Table n b) (placement : Placement n c) {edges : Edges n m}
    (rows : Rows (c := c) edges) where
  numbering : BusinessIndex.ReadyNumbering rows.batches.length
  coverage : BusinessIndex.ReadyCoverage numbering rows.batches
  table : BusinessIndex.Table (OriginalRows.graph edges) Copy.site (8*n*c) rows.batches.length
  registered : table = BusinessIndex.build (8*n*c) numbering rows.batches
  slots : Vector (Nat × Option (Fin rows.batches.length)) (8*n*c)
  slots_exact : ∀ a, slots.get a.index =
    (placement.root a,(BusinessIndex.fireSignal (NativeCopiedRows.fire cache placement a)).bind numbering.number)

def prepare {edges : Edges n m} (fallback : Copy n c) (cache : Table n b) (placement : Placement n c)
    (rows : Rows (c := c) edges) : Shared cache placement rows := by
  let writers := rows.batches
  let numbering := BusinessIndex.numberReady writers
  let cell := fun i : Fin (8*n*c) =>
    let a := Copy.decode fallback i.val
    (placement.root a,(BusinessIndex.fireSignal (NativeCopiedRows.fire cache placement a)).bind numbering.number)
  let slots := Vector.ofFn cell
  refine ⟨numbering,BusinessIndex.numbered_ready_coverage writers,BusinessIndex.build (8*n*c) numbering writers,
    rfl,slots,?_⟩
  intro a
  change slots.get a.index = _
  rw [show slots.get a.index = cell a.index from Vector.getElem_ofFn a.index.isLt]
  simp [cell]

variable {edges : Edges n m} {cache : Table n b} {placement : Placement n c} {rows : Rows (c := c) edges}

def readySlot (shared : Shared cache placement rows) (ports : RolePorts n c)
    (a : Copy n c) : Option (Fin rows.batches.length) :=
  let slot := shared.slots.get a.index
  if ports.root = slot.1 then slot.2
  else (IndexedNativeCalendar.templateSignal ports a).bind shared.numbering.number

theorem ready_home (shared : Shared cache placement rows) (ports : RolePorts n c)
    (a : Copy n c) (home : ports.root=placement.root a) :
    readySlot shared ports a = (shared.slots.get a.index).2 := by
  simp [readySlot,shared.slots_exact a,home]

private theorem ready_exact (shared : Shared cache placement rows) (ports : RolePorts n c)
    (templates : Templates cache placement ports) (a : Copy n c) :
    readySlot shared ports a = (IndexedNativeCalendar.templateSignal ports a).bind shared.numbering.number := by
  by_cases home : ports.root=placement.root a
  · simp only [readySlot,shared.slots_exact a,home,ite_true]
    unfold IndexedNativeCalendar.templateSignal
    rw [templates a]
    have same : ports.root=(NativeCopiedRows.fire cache placement a).root := home
    rw [same]
  · simp [readySlot,shared.slots_exact a,home]

def writer (shared : Shared cache placement rows) (ports : RolePorts n c)
    (templates : Templates cache placement ports) :
    IndexedNativeCalendar.Dispatch ports rows (8*n*c) rows.batches.length :=
  ⟨shared.numbering,shared.coverage,shared.table,shared.registered,Copy.index,readySlot shared ports,
    fun a => congrArg ProxyCalendar.Fire.address (templates a),ready_exact shared ports templates⟩

theorem writer_ready_home (shared : Shared cache placement rows) (ports : RolePorts n c)
    (templates : Templates cache placement ports) (a : Copy n c) (home : ports.root=placement.root a) :
    (writer shared ports templates).ready a = (shared.slots.get a.index).2 :=
  ready_home shared ports a home

def install (fallback : Copy n c) (shared : Shared cache placement rows) (jobs : List (Job n c r))
    (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports) :
    List (NativePatchedForest.Job (addressing fallback) rows (Copy n c) r (8*n*c) rows.batches.length) :=
  jobs.attach.map fun j =>
    ⟨j.val,NativePatchedCallback.setup j.val.original.location rows (addressing fallback),rfl,
      writer shared j.val.original.location.ports (templates j.val j.property)⟩

@[simp] theorem original_jobs (fallback : Copy n c) (shared : Shared cache placement rows)
    (jobs : List (Job n c r)) (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports) :
    (install fallback shared jobs templates).map NativePatchedForest.Job.original =
      jobs.map IndexedRootForest.Job.original := by
  simp [install,List.map_map,Function.comp_def,NativePatchedForest.Job.original]

@[simp] theorem install_length (fallback : Copy n c) (shared : Shared cache placement rows)
    (jobs : List (Job n c r)) (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports) :
    (install fallback shared jobs templates).length = jobs.length := by
  simp [install]

/-- Install the copied rows and shared writer table, and run the
measured chronological forest from the supplied physical state. -/
def run (compare : DecidableLE ℝ) (fallback : Copy n c) (cache : Table n b)
    (factor : ℝ≥0) (placement : Placement n c) (allowed : Registered edges c → Bool)
    (seeds : List Nat) (jobs : List (Job n c r))
    (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports)
    (book : Book (Copy n c) (Copy n c)) (routed : RoutedArchive (rootTable fallback placement) book.offers)
    (clocked : NativePatchedForest.Clocked book) :
    NativePatchedForestCost.Measured (Copy n c) (addressing fallback) (rootTable fallback placement) r :=
  let rows := NativeCopiedRows.compiled cache factor placement allowed
  let shared := prepare fallback cache placement rows
  NativePatchedForestCost.run (addressing fallback) compare (rootTable fallback placement) rows
    (registered edges fallback cache factor placement allowed) seeds (install fallback shared jobs templates)
    book routed clocked

theorem run_exact (compare : DecidableLE ℝ) (fallback : Copy n c) (cache : Table n b)
    (factor : ℝ≥0) (placement : Placement n c) (allowed : Registered edges c → Bool)
    (seeds : List Nat) (jobs : List (Job n c r))
    (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports)
    (book : Book (Copy n c) (Copy n c)) (routed : RoutedArchive (rootTable fallback placement) book.offers)
    (clocked : NativePatchedForest.Clocked book) :
    (run compare fallback cache factor placement allowed seeds jobs templates book routed clocked).result.output =
      NativeRootForest.run (NativeCopiedRows.compiled cache factor placement allowed) seeds
        (jobs.map IndexedRootForest.Job.original) book := by
  unfold run
  rw [NativePatchedForestCost.run_exact,NativePatchedForest.run_exact,original_jobs]

def start (compare : DecidableLE ℝ) (fallback : Copy n c) (cache : Table n b)
    (factor : ℝ≥0) (placement : Placement n c) (allowed : Registered edges c → Bool)
    (seeds : List Nat) (jobs : List (Job n c r))
    (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports) (source : Copy n c) :
    NativePatchedForestCost.Measured (Copy n c) (addressing fallback) (rootTable fallback placement) r :=
  run compare fallback cache factor placement allowed seeds jobs templates (GraphForest.initial source)
    (by simp [RoutedArchive,GraphForest.initial]) (by simp [NativePatchedForest.Clocked,GraphForest.initial])

theorem start_exact (compare : DecidableLE ℝ) (fallback : Copy n c) (cache : Table n b)
    (factor : ℝ≥0) (placement : Placement n c) (allowed : Registered edges c → Bool)
    (seeds : List Nat) (jobs : List (Job n c r))
    (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports) (source : Copy n c) :
    (start compare fallback cache factor placement allowed seeds jobs templates source).result.output =
      NativeRootForest.run (NativeCopiedRows.compiled cache factor placement allowed) seeds
        (jobs.map IndexedRootForest.Job.original) (GraphForest.initial source) :=
  run_exact compare fallback cache factor placement allowed seeds jobs templates (GraphForest.initial source) _ _

theorem start_archive_work (compare : DecidableLE ℝ) (fallback : Copy n c) (cache : Table n b)
    (factor : ℝ≥0) (placement : Placement n c) (allowed : Registered edges c → Bool)
    (seeds : List Nat) (jobs : List (Job n c r))
    (templates : ∀ job∈jobs, Templates cache placement job.original.location.ports) (source : Copy n c) :
    let measured := start compare fallback cache factor placement allowed seeds jobs templates source
    measured.activationChecks + measured.serialChecks + measured.writes ≤
      jobs.length + measured.result.output.opened.length + 2*measured.result.output.book.offers.length := by
  simpa [start,run,GraphForest.initial] using
    NativePatchedForestCost.archive_work (addressing fallback) compare (rootTable fallback placement)
      (NativeCopiedRows.compiled cache factor placement allowed)
      (registered edges fallback cache factor placement allowed) seeds
      (install fallback (prepare fallback cache placement _) jobs templates) (GraphForest.initial source)
      (by simp [RoutedArchive,GraphForest.initial]) (by simp [NativePatchedForest.Clocked,GraphForest.initial])

end UndirectedSSSP.NativeCopiedForest
