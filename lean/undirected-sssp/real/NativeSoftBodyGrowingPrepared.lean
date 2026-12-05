import NativePreparedQuotedAgenda
import NativePreparedQuotedPayments
import NativeSoftBodySlotPreparation

/-! Prepare the physical frame atlas and program in the same pass for each
quoted root. A global register stores the original root and ordinal of every
numbered handle, including passive roles with no named callback leaf. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeSoftBodyGrowingPrepared
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open OrderedCuts (rank original)
open MarkTree (Site)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (geometry q p)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "extent" => 8*q.addresses.size*(2*capacity q D)
local notation "force_" => fun (a : H) => NativeCalibratedWindows.roleForce (geometry q p) (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role
local notation "addr" => NativeCopiedForest.addressing (L).source

def positions : Vector (Nat × Nat) (extent) :=
  Vector.ofFn (fun i => original (cfg.family.clock ((addr).decode i)))

def ordinal (bank : Vector (Nat×Nat) d) (i : Fin d) (root : Nat) :=
  let cell := bank.get i
  if cell.1=root then cell.2 else 0

private theorem first (t : MarkTree.Tree ℝ) : rank (MarkTree.root t)=0 := by
  induction t with
  | vertex => rfl
  | join l w r il ir => exact il

theorem ranked (j : J) (listed : j∈(L).jobs) (a : H) :
    ordinal (positions q p D cfg) ((addr).slot a) j.root.val=
      rank ((NativePreparedQuotedService.location q p D cfg (routing j listed) j listed).address a) := by
  rw [NativePreparedQuotedService.ordinal]
  have read : (positions q p D cfg).get ((addr).slot a)=original (cfg.family.clock a) := by
    change (Vector.ofFn _).get ((addr).slot a)=_
    rw [show (Vector.ofFn (fun i => original (cfg.family.clock ((addr).decode i)))).get ((addr).slot a)=_
      from Vector.getElem_ofFn ((addr).slot a).isLt,(addr).decode_slot]
  unfold ordinal
  rw [read]
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  let point := cfg.family.clock a
  change (if point.tree=i.val then rank point.site else 0)=rank (NativeFiberJobs.address cfg.family i.val a)
  unfold NativeFiberJobs.address
  by_cases same : point.tree=i.val
  · rw [if_pos same,dite_eq_left (show (NativeFiberJobs.point cfg.family a).tree=i.val from same)]
    have cast_rank {u v : MarkTree.Tree ℝ} (eq : u=v) (s : Site u) :
        rank (eq ▸ s)=rank s := by subst v;rfl
    exact (cast_rank _ _).symm
  · rw [if_neg same,dite_eq_right (show ¬(NativeFiberJobs.point cfg.family a).tree=i.val from same),first]

structure Prepared where
  job : J
  listed : job∈(L).jobs
  machine : NativeSoftBodySlotPreparation.Machine G (NativeCappedMemory.anchors q p D) (NativeColdLeaves.width job.original.tree)
    (NativePreparedQuotedService.tree q p D cfg (routing job listed) job listed)
  checked : machine.code=NativePreparedQuotedService.compile q p D cfg (routing job listed) job listed
  force : H→ℝ
  force_eq : force=(force_)
  writer : IndexedNativeCalendar.Dispatch job.original.location.ports (R) (extent) (R).batches.length

def prepare (j : J) (listed : j∈(L).jobs) (force : H→ℝ) (force_ok : force=(force_))
    (writer : IndexedNativeCalendar.Dispatch j.original.location.ports (R) (extent) (R).batches.length) :
    Prepared q p D cfg routing := by
  let quotes := routing j listed
  let route := fun a b => (quotes a b).leg
  let reserve := NativePhysicalReserveTable.reserve route j.original.tree j.original.location.handle
  let spare := NativePhysicalReserveTable.spare route j.original.tree j.original.location.handle
  let slots := NativePreparedQuotedLayout.slots q p D cfg j listed
  let t := NativePreparedQuotedService.tree q p D cfg quotes j listed
  let fit := NativePreparedQuotedService.payment q p D cfg quotes j listed
  let pos := NativePreparedQuotedService.widths q p D cfg quotes j listed
  have size_ : rank.lpack t≤2^NativeColdLeaves.width j.original.tree :=
    (NativeRetimePayment.size fit).le.trans (Nat.le_of_lt Nat.lt_log2_self)
  let machine := NativeSoftBodySlotPreparation.machine (L).source route spare reserve slots.names t pos size_
  have ready := NativeSoftBodySlotPreparation.machine_code (L).source route spare reserve slots.names t pos size_
  have code : machine.code=NativePreparedQuotedService.compile q p D cfg quotes j listed :=
    Option.some.inj (ready.symm.trans (Option.some_get _).symm)
  exact ⟨j,listed,machine,code,force,force_ok,writer⟩

def jobs : List (Prepared q p D cfg routing) :=
  let shared := NativeCopiedForest.prepare (L).source (T) (L).placement (R)
  let force := force_
  (L).jobs.attach.map fun j => prepare q p D cfg routing j.1 j.2 force rfl
    (NativeCopiedForest.writer shared j.1.original.location.ports ((L).templates j.1 j.2))

theorem listed_jobs : (jobs q p D cfg routing).map (·.job)=(L).jobs := by
  unfold jobs
  simp only [List.map_map]
  exact List.attach_map_subtype_val _

end UndirectedSSSP.NativeSoftBodyGrowingPrepared
