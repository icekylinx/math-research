import IndexedNativeCalendar
import IndexedRootForest

/-! The indexed root forest shares one physical writer table and one
direct-address registration of each role's ready slot. Each callback
delivers its physical work once, and its resulting proposals feed both
the local machine and the running archive index. -/

noncomputable section

namespace UndirectedSSSP.DualIndexedForest

open scoped NNReal
open NativeRoles (Address Placement ReadyPlacement)
open PhysicalBusiness (GraphRows)
open ClosedPhysicalRoot (Ports Book)
open IndexedRootForest (Job RegisteredRows Result RoutedArchive)

variable {n m k r : Nat} {source : Fin n} {es : OriginalMarks.Original n m}
variable {prepared : OriginalMarks.Prepared es source k}

abbrev RoleRows (es : OriginalMarks.Original n m) :=
  GraphRows (OriginalRows.graph (HardeningPipeline.edges es)) Address.site

abbrev RolePorts (n : Nat) := Ports (Address n) (Address n)

abbrev RoleJob (n r : Nat) := Job (Address n) (Address n) r

/-- A root's ports retain the physical role address, body, and container
from the static registration. Its event may overwrite the root field. -/
def Templates (geometry : HardeningPipeline.Geometry es prepared) (placement : Placement n)
    (ports : RolePorts n) : Prop :=
  ∀ a, ports.template a = NativeRoles.fire (NativeRoles.table geometry) placement a

theorem templates_ports (geometry : HardeningPipeline.Geometry es prepared) (placement : Placement n)
    (root : Nat) (bottom : Address n → ℝ) :
    Templates geometry placement (NativeRoles.ports geometry placement root bottom) :=
  fun _ => rfl

/-- The bucket storage and pre-numbered ready roles are independent of the
job's entry archive and are allocated once for the whole forest. -/
structure Shared (geometry : HardeningPipeline.Geometry es prepared) (placement : Placement n)
    (rows : RoleRows es) where
  numbering : BusinessIndex.ReadyNumbering rows.batches.length
  coverage : BusinessIndex.ReadyCoverage numbering rows.batches
  batches : BusinessIndex.Table (OriginalRows.graph (HardeningPipeline.edges es)) Address.site
    (8*n) rows.batches.length
  registered : batches = BusinessIndex.build (8*n) numbering rows.batches
  slots : Vector (Nat × Option (Fin rows.batches.length)) (8*n)
  slots_exact : ∀ a, slots.get a.index =
    (placement.root a, (BusinessIndex.fireSignal (NativeRoles.fire (NativeRoles.table geometry) placement a)).bind
      numbering.number)

def prepare (geometry : HardeningPipeline.Geometry es prepared) (placement : Placement n)
    (rows : RoleRows es) : Shared geometry placement rows := by
  let writers := rows.batches
  let numbering := BusinessIndex.numberReady writers
  let cache := NativeRoles.table geometry
  let row := fun i : Fin (8*n) =>
    let a := Address.decode source i.val
    (placement.root a, (BusinessIndex.fireSignal (NativeRoles.fire cache placement a)).bind numbering.number)
  let slots := Vector.ofFn row
  refine ⟨numbering,BusinessIndex.numbered_ready_coverage writers,BusinessIndex.build (8*n) numbering writers,
    rfl,slots,?_⟩
  intro a
  change slots.get a.index = _
  rw [show slots.get a.index = row a.index from Vector.getElem_ofFn a.index.isLt]
  simp only [row,Address.decode_index]
  rfl

variable {geometry : HardeningPipeline.Geometry es prepared} {placement : Placement n} {rows : RoleRows es}

/-- An installed role at its own root takes a direct ready-slot lookup.
The other branch preserves delivery equivalence for arbitrary lookups
through ports whose root overrides the role's native home. -/
def readySlot (shared : Shared geometry placement rows) (ports : RolePorts n)
    (a : Address n) : Option (Fin rows.batches.length) :=
  let slot := shared.slots.get a.index
  if ports.root = slot.1 then slot.2
  else (IndexedNativeCalendar.templateSignal ports a).bind shared.numbering.number

theorem ready_home (shared : Shared geometry placement rows) (ports : RolePorts n)
    (a : Address n) (home : ports.root = placement.root a) :
    readySlot shared ports a = (shared.slots.get a.index).2 := by
  simp only [readySlot, shared.slots_exact a, home, ite_true]

private theorem ready_exact (shared : Shared geometry placement rows) (ports : RolePorts n)
    (templates : Templates geometry placement ports) (a : Address n) :
    readySlot shared ports a = (IndexedNativeCalendar.templateSignal ports a).bind shared.numbering.number := by
  by_cases home : ports.root = placement.root a
  · simp only [readySlot,shared.slots_exact a,home,ite_true]
    unfold IndexedNativeCalendar.templateSignal
    rw [templates a]
    have root : ports.root = (NativeRoles.fire (NativeRoles.table geometry) placement a).root := home
    rw [root]
  · simp only [readySlot,shared.slots_exact a,home,ite_false]

/-- Reuse the verified finite two-bucket delivery at each native root. -/
def writer (shared : Shared geometry placement rows) (ports : RolePorts n)
    (templates : Templates geometry placement ports) :
    IndexedNativeCalendar.Dispatch ports rows (8*n) rows.batches.length :=
  ⟨shared.numbering,shared.coverage,shared.batches,shared.registered,Address.index,readySlot shared ports,
    fun a => congrArg ProxyCalendar.Fire.address (templates a),ready_exact shared ports templates⟩

theorem writer_ready_home (shared : Shared geometry placement rows) (ports : RolePorts n)
    (templates : Templates geometry placement ports) (a : Address n) (home : ports.root = placement.root a) :
    (writer shared ports templates).ready a = (shared.slots.get a.index).2 :=
  ready_home shared ports a home

def dispatch (shared : Shared geometry placement rows) (ports : RolePorts n)
    (templates : Templates geometry placement ports) :
    NativeArchiveIndex.Dispatch ports rows :=
  let work := writer shared ports templates
  ⟨IndexedNativeCalendar.deliver work,IndexedNativeCalendar.deliver_same work⟩

/-- Build both the business index and the archive index once and feed each
new proposal to the latter, without revisiting unrelated writer batches. -/
def run (compare : DecidableLE ℝ) (geometry : HardeningPipeline.Geometry es prepared) (placement : Placement n)
    (rows : RoleRows es) (registered : RegisteredRows (IndexedRootForest.roleRoots source placement) rows)
    (seeds : List Nat) (jobs : List (RoleJob n r))
    (templates : ∀ job ∈ jobs, Templates geometry placement job.original.location.ports)
    (book : Book (Address n) (Address n))
    (routed : RoutedArchive (IndexedRootForest.roleRoots source placement) book.offers) :
    Result (Address n) (Address n) r (IndexedRootForest.roleRoots source placement) :=
  let shared := prepare geometry placement rows
  IndexedRootForest.runWith compare (IndexedRootForest.roleRoots source placement) rows registered seeds jobs
    (fun job member => dispatch shared job.original.location.ports (templates job member)) book routed

theorem run_exact (compare : DecidableLE ℝ) (geometry : HardeningPipeline.Geometry es prepared) (placement : Placement n)
    (rows : RoleRows es) (registered : RegisteredRows (IndexedRootForest.roleRoots source placement) rows)
    (seeds : List Nat) (jobs : List (RoleJob n r))
    (templates : ∀ job ∈ jobs, Templates geometry placement job.original.location.ports)
    (book : Book (Address n) (Address n))
    (routed : RoutedArchive (IndexedRootForest.roleRoots source placement) book.offers) :
    (run compare geometry placement rows registered seeds jobs templates book routed).output =
      NativeRootForest.run rows seeds (jobs.map Job.original) book :=
  IndexedRootForest.runWith_exact compare _ rows registered seeds jobs _ book routed

theorem run_initial_exact (compare : DecidableLE ℝ) (geometry : HardeningPipeline.Geometry es prepared)
    (placement : Placement n) (rows : RoleRows es)
    (registered : RegisteredRows (IndexedRootForest.roleRoots source placement) rows)
    (seeds : List Nat) (jobs : List (RoleJob n r))
    (templates : ∀ job ∈ jobs, Templates geometry placement job.original.location.ports)
    (start : Address n) :
    (run compare geometry placement rows registered seeds jobs templates (GraphForest.initial start)
      (by simp [RoutedArchive,GraphForest.initial])).output =
      NativeRootForest.run rows seeds (jobs.map Job.original) (GraphForest.initial start) :=
  run_exact compare geometry placement rows registered seeds jobs templates (GraphForest.initial start) _

end UndirectedSSSP.DualIndexedForest
