import NativeAssignedRegistrationBook
import NativeAssignedRegularRows
import NativeMarkedFiberJobs

/-! Actual numbered role operations supply the first-adjustment scan.
The registration uses the existing cursor-emitted old coordinate table;
all copies of a logical base share one assignment cell. Parallel original
IDs and distinct launch ordinals remain independent input occurrences. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularRegistration
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy Registered)
open NativeMarkedFiberJobs (Anchors slots marks live location)
open NativeRoles (Table)
open NativeRegularExtremes (Side side)
open NativeOldRegistration (base)
open NativeAssignedRegularRows (Directory Input)
open OrderedCuts (Location)

variable {n b count : Nat} {trees : Nat→ClockTree}
  (A : Anchors n trees) (fallback : Location trees) (missing : Copy n (slots count A))

abbrev Key := Fin (8*n*slots count A)
def baseCopy (a : Copy n (slots count A)) : Copy n (slots count A) := ⟨base a.role,a.slot⟩
def key (a : Copy n (slots count A)) : Key (count:=count) A := (baseCopy A a).index

def whereAt (i : Key (count:=count) A) : Location trees :=
  location count A fallback (Copy.decode missing i.val)

def allowance (data : Table n b) (ε : ℝ) (i : Key (count:=count) A) : ℝ :=
  ε*((data.get (Copy.decode missing i.val).site).radius:ℝ)

def direction (i : Key (count:=count) A) : Side := side (Copy.decode missing i.val).role.role

private theorem base_twice (a : NativeRoles.Address n) : base (base a)=base a := by
  cases a with | mk v r => cases r <;> rfl

@[simp] theorem old_key (a : Copy n (slots count A)) :
    whereAt A fallback missing (key A a)=location count A fallback a := by
  simp only [whereAt,key,Copy.decode_index,location,baseCopy,base_twice]

@[simp] theorem allowance_key (data : Table n b) (ε : ℝ) (a : Copy n (slots count A)) :
    allowance A missing data ε (key A a)=ε*((data.get a.site).radius:ℝ) := by
  simp only [allowance,key,Copy.decode_index,Copy.site,baseCopy,base]

@[simp] theorem direction_key (a : Copy n (slots count A)) :
    direction A missing (key A a)=side a.role.role := by
  simp only [direction,key,Copy.decode_index,baseCopy,base]
  cases a.role.role <;> rfl

def coordinates : Vector (Nat×Nat) (8*n*slots count A) :=
  let pointers := NativeClockOffsets.pointers count (marks A) fallback (slots count A)
  Vector.ofFn fun i =>
    let a := Copy.decode missing i.val
    (pointers.get (base a.role).index).get a.slot

theorem coordinate_exact (i : Key (count:=count) A) :
    (coordinates A fallback missing).get i=NativeClockQueries.encode (whereAt A fallback missing i) := by
  have read : (coordinates A fallback missing).get i=
      ((NativeClockOffsets.pointers count (marks A) fallback (slots count A)).get
        (base (Copy.decode missing i.val).role).index).get (Copy.decode missing i.val).slot := Vector.getElem_ofFn _
  rw [read]
  exact NativeClockOffsets.pointers_read count (marks A) fallback _
    (NativeOldFibers.capacity_bound count (marks A)) _ _

def directory : Directory (whereAt A fallback missing) count :=
  NativeAssignedRegularRows.prepare _ (coordinates A fallback missing) (coordinate_exact A fallback missing)

/-- Use the same arrays for old permission tests and assigned LCA rows. -/
def directoryAt (B : NativeAssignedRegistrationBook.Book n (slots count A) count)
    (ready : B=NativeAssignedRegistrationBook.build count A fallback) : Directory (whereAt A fallback missing) count :=
  { coordinates := Vector.ofFn (fun i => B.point (Copy.decode missing i.val))
    exact := fun i => by
      rw [show (Vector.ofFn (fun i : Key (count:=count) A => B.point (Copy.decode missing i.val))).get i=
        B.point (Copy.decode missing i.val) from Vector.getElem_ofFn _,ready]
      exact NativeAssignedRegistrationBook.point_exact _ _ _ _
    roots := B.roots
    roots_exact := fun i => by rw [ready];exact NativeAssignedRegularRows.bank_read i
    payloads := Vector.ofFn (fun i : Fin count => NativeAssignedFlatEuler.cache (trees i.val))
    payloads_exact := fun _ => Vector.getElem_ofFn _ }

theorem directoryAt_eq : directoryAt A fallback missing (NativeAssignedRegistrationBook.build count A fallback) rfl=
    directory A fallback missing := rfl

def layout : NativeCopiedRows.Placement n (slots count A) := ⟨live count A,fun _ => 0,fun _ => 0⟩

variable {m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {prepared : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es prepared)
  (ε : ℝ) (factor : ℝ≥0)

/-- The index and copied offset table are prepared outside the row loop. -/
def rowsAt (bank : NativeAssignedRegistrationBook.Book n (slots count A) count) :=
  let occupied : NativeCopiedRows.Placement n (slots count A) := ⟨bank.live,fun _ => 0,fun _ => 0⟩
  NativeCopiedRows.register (NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor)
    occupied (bank.permits ε factor (NativeRoles.table g))

def rows := rowsAt (count:=count) A g ε factor (NativeAssignedRegistrationBook.build count A fallback)

theorem rows_legacy :
    rows (count:=count) A fallback g ε factor=
      NativeCopiedRows.register (NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor)
        (layout A) (NativeClockQueries.permits (NativeClockQueries.makeBank (fun i : Fin count => trees i.val))
          (NativeClockOffsets.pointers count (marks A) fallback (slots count A)) ε factor (NativeRoles.table g)) := by
  have occupied := funext (NativeAssignedRegistrationBook.live_exact count A fallback)
  have permits := funext (NativeAssignedRegistrationBook.permits_legacy (edges:=HardeningPipeline.edges es)
    count A fallback ε factor (NativeRoles.table g))
  unfold rows rowsAt layout
  rw [occupied,permits]

theorem rows_exact (inside : fallback.tree<count) :
    rows (count:=count) A fallback g ε factor=
      NativeCopiedRows.register (NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor)
        (layout A) (NativeOldRegistration.permits (NativeMarkedFiberJobs.table count A fallback) ε factor (NativeRoles.table g)) := by
  rw [rows_legacy]
  exact NativeClockOffsets.register_exact count (marks A) fallback _ (NativeOldFibers.capacity_bound count (marks A))
    inside ε factor (NativeRoles.table g) (layout A)

private theorem tail_rule (r : NativeRoles.Role) (no : side r≠.front) : NativeDelays.front r=false := by
  cases r <;> simp_all [side,NativeDelays.front]

private theorem head_rule (r : NativeRoles.Role) (no : side r≠.rear) : NativeDelays.rear r=false := by
  cases r <;> simp_all [side,NativeDelays.rear]

def operation (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor)
    (row : Registered (HardeningPipeline.edges es) (slots count A))
    (issued : row∈rows A fallback g ε factor) :
    Input (count:=count) (whereAt A fallback missing)
      (allowance A missing (NativeRoles.table g) ε) (direction A missing) := by
  have registered := (rows_exact A fallback g ε factor inside) ▸ issued
  obtain ⟨named,onA,onB,_,legal⟩ := (NativeCopiedRows.register_exact _ _ _ row).mp registered
  have protects := NativeDelays.operation_protected ep large g (List.fst_mem_of_mem_zipIdx named)
  have budgets := NativeDelays.row_allowances ε factor row.op.tail.role row.op.head.role
    ((NativeRoles.table g).get row.tail.site) ((NativeRoles.table g).get row.head.site)
    ((HardeningPipeline.edges es).get row.op.id).weight
  change (NativeDelays.operation ε factor (NativeRoles.table g) row.op).tailAllowance=_ ∧
    (NativeDelays.operation ε factor (NativeRoles.table g) row.op).headAllowance=_ at budgets
  exact {
    tail := key A row.tail
    head := key A row.head
    work := (NativeDelays.operation ε factor (NativeRoles.table g) row.op).work
    root_bound := by
      rw [old_key]
      exact (NativeMarkedFiberJobs.actual_mark A count fallback row.tail onA).1
    legal := by
      rw [old_key,old_key,allowance_key,allowance_key,←budgets.1,←budgets.2]
      exact legal
    tail_safe := by
      intro no
      rw [direction_key] at no
      rw [allowance_key,←budgets.1]
      exact protects.1 (tail_rule _ no)
    head_safe := by
      intro no
      rw [direction_key] at no
      rw [allowance_key,←budgets.2]
      exact protects.2 (head_rule _ no) }

def inputsAt (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor)
    (B : NativeAssignedRegistrationBook.Book n (slots count A) count)
    (ready : B=NativeAssignedRegistrationBook.build count A fallback) :=
  (rowsAt A g ε factor B).attach.map fun row =>
    operation A fallback missing g ε factor inside ep large row.val
      (by simpa only [rows,←ready] using row.property)

def inputs (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :=
  (rows A fallback g ε factor).attach.map (fun row => operation A fallback missing g ε factor inside ep large row.val row.property)

def requests (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :=
  let entries := directory A fallback missing
  NativeAssignedRegularRows.generated (whereAt A fallback missing)
    (allowance A missing (NativeRoles.table g) ε) (direction A missing) entries
    (inputs A fallback missing g ε factor inside ep large)

def compile (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :=
  NativeAssignedRegularScan.run (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
    (requests A fallback missing g ε factor inside ep large)

theorem valid (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :
    NativeAssignedRegularScan.Valid (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
      (compile A fallback missing g ε factor inside ep large).words :=
  NativeAssignedRegularScan.valid (whereAt A fallback missing) (allowance A missing (NativeRoles.table g) ε)
    (requests A fallback missing g ε factor inside ep large)

theorem input_count (inside : fallback.tree<count) (ep : 0≤ε) (large : 1≤factor) :
    (inputs A fallback missing g ε factor inside ep large).length≤64*m*(slots count A)^3 := by
  simp only [inputs,List.length_map,List.length_attach,rows_legacy]
  have registered := NativeCopiedRows.register_count
    (NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor) (layout A)
    (NativeClockQueries.permits (NativeClockQueries.makeBank (fun i : Fin count => trees i.val))
      (NativeClockOffsets.pointers count (marks A) fallback (slots count A)) ε factor (NativeRoles.table g))
  have operations := NativeRoles.operations_size (edges:=HardeningPipeline.edges es) (NativeRoles.table g) factor
  have bound := Nat.mul_le_mul_right (slots count A) (Nat.mul_le_mul_right (slots count A)
    (Nat.mul_le_mul_right (slots count A) operations))
  exact registered.trans (by simpa only [pow_succ,pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] using bound)

end UndirectedSSSP.NativeAssignedRegularRegistration
