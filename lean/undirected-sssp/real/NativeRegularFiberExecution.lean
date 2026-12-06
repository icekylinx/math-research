import NativeExtremeAnchors
import NativeFiberPayments
import NativeMarkedFiberJobs

/-! The first adjustment installed in the source-seeded copied executor.
The original dense copy IDs and the original registration predicates are
unchanged. The per-job calendar, actual callback roster and passive
pointers use the relocated physical leaves. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRegularFiberExecution
open scoped NNReal
open NativeRegularExtremes (Frame Side side)
open NativeExtremeGroups (Endpoint build position)
open NativeCappedForest (ClockTree)
open NativeMarkedFiberJobs (Anchors slots live location table handles handles_exact)
open NativeRoles (Address Table Edges)
open NativeCopiedRows (Copy Registered)
open NativeOldRegistration (base Fibers test localTest)
open NativeOldFibers (leaves leaves_mem)
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open OrderedCuts (rank Location original Hierarchy permits)
open MarkTree (Site)
open CompleteNativeGrid (PositiveWidths)

variable {n m b count : Nat} {trees : Nat → ClockTree}

def plan (data : Table n b) (ε : ℝ) (a : Address n) : Endpoint :=
  ⟨side a.role,ε*((data.get a.site).radius : ℝ)⟩

private theorem base_plan (data : Table n b) (ε : ℝ) (a : Address n) :
    plan data ε (base a)=plan data ε a := by
  obtain ⟨v,r⟩ := a
  cases r <;> rfl

def config (data : Table n b) (ε : ℝ) (A : Anchors n trees) (i : Nat) (u : Site (trees i)) : Endpoint :=
  ((A i u).map (plan data ε)).getD ⟨.fixed,0⟩

def frames (data : Table n b) (ε : ℝ) (A : Anchors n trees) (i : Nat) :=
  build (trees i) (config data ε A i) (leaves (trees i))

abbrev after (data : Table n b) (ε : ℝ) (A : Anchors n trees) :=
  NativeExtremeAnchors.trees' (frames data ε A)

def moved (data : Table n b) (ε : ℝ) (A : Anchors n trees) (x : Location trees) : Location (after data ε A) :=
  ⟨x.tree,position (config data ε A x.tree) (leaves (trees x.tree)) x.site⟩

private theorem unmoved_keys (data : Table n b) (ε : ℝ) (A : Anchors n trees) (x y : Location trees)
    (same : original (moved data ε A x) = original (moved data ε A y)) : original x=original y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨roots,ports⟩ := Prod.mk.inj same
  change i=j at roots
  subst j
  have actual := NativeFiberJobs.rank_injective _ ports
  have equal := NativeExtremeGroups.position_unique (trees i) (config data ε A i) (leaves (trees i))
    (leaves_mem x) (leaves_mem y) actual
  rw [equal]

variable (data : Table n b) (ε : ℝ) (A : Anchors n trees) (count : Nat) (fallback : Location trees)

abbrev clock (a : Copy n (slots count A)) := moved data ε A (location count A fallback a)

def family (scope : Copy n (slots count A) → Nat) (bottom : Copy n (slots count A) → ℝ)
    (widths : ∀ i : Fin count,PositiveWidths (trees i.val)) : NativeFiberJobs.Family n (slots count A) count where
  trees := after data ε A
  fibers := NativeExtremeAnchors.fibers (frames data ε A) (table count A fallback)
  live := live count A
  scope := scope
  bottom := bottom
  clock := clock data ε A count fallback
  names := NativeFiberNameIndex.inverse (after data ε A) count (fun a => original (clock data ε A count fallback a)) (handles data count A)
  widths := fun i => (frames data ε A i.val).positive (widths i)

private theorem named (a : Copy n (slots count A)) (active : live count A a=true) :
    let loc := location count A fallback a
    config data ε A loc.tree loc.site=plan data ε a.role := by
  intro loc
  have tag := (NativeMarkedFiberJobs.actual_mark A count fallback a active).2
  change (A loc.tree loc.site).map base = some (base a.role) at tag
  cases read : A loc.tree loc.site with
  | none => simp [read] at tag
  | some x =>
    have eq : base x=base a.role := by simpa only [read,Option.map_some,Option.some.injEq] using tag
    simpa [config,read] using (base_plan data ε x).symm.trans ((congrArg (plan data ε) eq).trans (base_plan data ε a.role))

private def moveAs (frames : ∀ j, Frame (trees j)) (dir : Side) (amount : ℝ) (u : Location trees) :
    Location (NativeExtremeAnchors.trees' frames) := ⟨u.tree,(frames u.tree).place dir amount u.site⟩

private theorem moveAs_eq (a : Copy n (slots count A)) (active : live count A a=true) :
    clock data ε A count fallback a=
      moveAs (frames data ε A) (side a.role.role) (ε*((data.get a.site).radius : ℝ)) (location count A fallback a) := by
  let x := location count A fallback a
  have assigned := named data ε A count fallback a active
  change config data ε A x.tree x.site = plan data ε a.role at assigned
  change (⟨x.tree,(frames data ε A x.tree).place (config data ε A x.tree x.site).side
     (config data ε A x.tree x.site).allowance x.site⟩ : Location (after data ε A)) = _
  rw [assigned]
  rfl

private theorem transfer {trees : Nat → ClockTree} (f : ∀ i, Frame (trees i)) (old work : ℝ)
    (tail head : Side) (a b : ℝ) (x y : Location trees) (accepted : test old x y=true)
    (localRule : ∀ i, ∀ (u v : Site (trees i)), permits old u v → permits work ((f i).place tail a u) ((f i).place head b v)) :
    test work (moveAs f tail a x) (moveAs f head b y)=true := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases same : i=j
  · subst j
    have tested : localTest old x y=true := by simpa [test] using accepted
    have valid := (NativeOldRegistration.localTest_exact ..).mpr (localRule i x y ((NativeOldRegistration.localTest_exact ..).mp tested))
    simpa [moveAs,test] using valid
  · have forward : i<j := by simpa [test,same] using accepted
    simp [moveAs,test,same,forward]

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) {trees : Nat → ClockTree}
  (A : Anchors q.addresses.size trees) (count : Nat) (fallback : Location trees)
  (scope : Copy q.addresses.size (slots count A) → Nat) (bottom : Copy q.addresses.size (slots count A) → ℝ)
  (widths : ∀ i : Fin count,PositiveWidths (trees i.val)) (ε : ℝ) (start : Fin (slots count A))

local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "X" => family T ε A count fallback scope bottom widths
abbrev program := NativeFiberJobs.layout q p X ε start
local notation "L" => program q p A count fallback scope bottom widths ε start

theorem covers (a : Copy q.addresses.size (slots count A)) (active : live count A a=true)
    (present : NativeBaseJobs.real T a.role=true) : NativeCopiedAdmission.Covers L a := by
  let loc := location count A fallback a
  let current := clock T ε A count fallback a
  let i : Fin count := ⟨loc.tree,(NativeMarkedFiberJobs.actual_mark A count fallback a active).1⟩
  have found : (X).names i current.site=some a := by
    apply NativeFiberNameIndex.finds
    · intro x hx y hy eq
      obtain ⟨lx,rx⟩ := (handles_exact T count A x).mp hx
      obtain ⟨ly,ry⟩ := (handles_exact T count A y).mp hy
      exact NativeMarkedFiberJobs.live_unique A count fallback T lx ly rx ry (unmoved_keys T ε A _ _ eq)
    · exact (handles_exact T count A a).mpr ⟨active,present⟩
    · rfl
  apply NativeFiberJobs.covers q p X ε start a i current.site
  exact (NativeFiberJobs.handle_iff X T i current.site a).mpr ⟨found,active,present,rfl⟩

/-- Exact old predicates still decide which physical triples enter the
new executor. The original physical ordinal, all three copy indices,
the live mask, and the root/container IDs stay available. -/
theorem permits_exact (row : Registered (HardeningPipeline.edges q.numerical) (slots count A)) :
    (L).permits row = NativeOldRegistration.permits (table count A fallback) ε p.guard T row :=
  NativeExtremeAnchors.permits_exact (frames T ε A) (table count A fallback) ε p.guard T row

theorem operation (shape : ∀ i,Hierarchy (trees i)) (ep : 0≤ε) (large : 1≤p.guard)
    (row : Registered (HardeningPipeline.edges q.numerical) (slots count A))
    (registered : row∈NativeCopiedRows.register (NativeRoles.operations _ T p.guard) (L).placement (L).permits) :
    test (NativeDelays.operation ε p.guard T row.op).work (NativeFiberJobs.point X row.tail) (NativeFiberJobs.point X row.head)=true := by
  obtain ⟨issued,onA,onB,_,legal⟩ := (NativeCopiedRows.register_exact _ _ _ _).mp registered
  have old := (permits_exact q p A count fallback scope bottom widths ε start row).symm.trans legal
  let command := NativeDelays.operation ε p.guard T row.op
  let ya := location count A fallback row.tail
  let yb := location count A fallback row.head
  change test command.barrier ya yb=true at old
  change test command.work (clock T ε A count fallback row.tail) (clock T ε A count fallback row.head)=true
  rw [moveAs_eq T ε A count fallback row.tail onA,moveAs_eq T ε A count fallback row.head onB]
  have allowances := NativeDelays.row_allowances ε p.guard row.op.tail.role row.op.head.role
    ((T).get row.tail.site) ((T).get row.head.site) ((HardeningPipeline.edges q.numerical).get row.op.id).weight
  change command.tailAllowance=_ ∧ command.headAllowance=_ at allowances
  rw [←allowances.1,←allowances.2]
  apply transfer (frames T ε A) command.barrier command.work _ _ _ _ ya yb old
  exact fun i u v step => NativeRegularExtremes.operation G ε ep p.guard large (List.fst_mem_of_mem_zipIdx issued)
    (frames T ε A i) (shape i) u v step

theorem hook (shape : ∀ i,Hierarchy (trees i)) (ep : 0≤ε) (wake : NativeRoles.Wake q.addresses.size)
    (generated : wake∈NativeRoles.wakes T) (j k : Fin (slots count A))
    (host : live count A ⟨⟨wake.host,.hard⟩,j⟩=true) (guest : live count A ⟨⟨wake.guest,.late⟩,k⟩=true)
    (old : test (NativeDelays.hook ε T wake).barrier ((table count A fallback).location ⟨wake.host,.hard⟩ j)
      ((table count A fallback).location ⟨wake.guest,.late⟩ k)=true) :
    test (ε*wake.beta) (NativeFiberJobs.point X ⟨⟨wake.host,.hard⟩,j⟩) (NativeFiberJobs.point X ⟨⟨wake.guest,.late⟩,k⟩)=true := by
  let x : Copy q.addresses.size (slots count A) := ⟨⟨wake.host,.hard⟩,j⟩
  let y : Copy q.addresses.size (slots count A) := ⟨⟨wake.guest,.late⟩,k⟩
  change test (ε*wake.beta) (clock T ε A count fallback x) (clock T ε A count fallback y)=true
  rw [moveAs_eq T ε A count fallback x host,moveAs_eq T ε A count fallback y guest]
  have hard : ((T).get wake.host).hard=true := by
    rw [NativeRoles.table_read]
    exact (NativeRoles.wake_host G wake generated).1
  have zero := NativeDelays.hard_radius_zero G wake.host hard
  change test _ (moveAs _ .fixed (ε*((T).get wake.host).radius) _) (moveAs _ .rear (ε*((T).get wake.guest).radius) _)=true
  rw [zero,NNReal.coe_zero,mul_zero]
  apply transfer (frames T ε A) (NativeDelays.hook ε T wake).barrier (ε*wake.beta) _ _ _ _
    (location count A fallback x) (location count A fallback y) old
  exact fun i u v step => NativeRegularExtremes.hook G ε ep generated (frames T ε A i) (shape i) u v step

private theorem work_nonnegative (ep : 0≤ε) (op : NativeRoles.Operation (HardeningPipeline.edges q.numerical)) :
    0≤(NativeDelays.operation ε p.guard T op).work :=
  NativeDelays.row_work_nonneg ep p.guard _ _ _ _ _ (NativeDelays.cached_beta_nonneg G op.tail.site)

/-- The actual same-job barrier between a recorded callback and even a
passive target is charged at the original row's working delay. -/
theorem issued_bound (shape : ∀ i,Hierarchy (trees i)) (ep : 0≤ε) (large : 1≤p.guard)
    (row : Registered (HardeningPipeline.edges q.numerical) (slots count A))
    (registered : row∈NativeCopiedRows.register (NativeRoles.operations _ T p.guard) (L).placement (L).permits)
    (x : NativeCopiedAdmission.Seen L row.tail) :
    (L).placement.root row.tail < (L).placement.root row.head ∨ ((L).placement.root row.tail=(L).placement.root row.head ∧
      ProxyCalendar.ObservedForest.barrier x.sample.reading.address (x.root.job.location.address row.head)≤
        (NativeDelays.operation ε p.guard T row.op).work) :=
  NativeFiberPayments.bound q p X ε start x _ (work_nonnegative q p ε ep row.op)
    (operation q p A count fallback scope bottom widths ε start shape ep large row registered)

/-- A strict margin at the original row's working price yields the
chronological receipt for two physical observations of the moved program. -/
theorem issued_paid (shape : ∀ i,Hierarchy (trees i)) (ep : 0≤ε) (large : 1≤p.guard)
    (row : Registered (HardeningPipeline.edges q.numerical) (slots count A))
    (registered : row∈NativeCopiedRows.register (NativeRoles.operations _ T p.guard) (L).placement (L).permits)
    (x : NativeCopiedAdmission.Seen L row.tail) (y : NativeCopiedAdmission.Seen L row.head)
    (margin : x.record.1.key+(NativeDelays.operation ε p.guard T row.op).work<
      (NativeRoles.baselines G (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q)).baseline row.head.role.index.val) :
    NativeCopiedAdmission.Paid x y :=
  NativeFiberPayments.paid q p X ε start x y _ (work_nonnegative q p ε ep row.op)
    (operation q p A count fallback scope bottom widths ε start shape ep large row registered) margin

end UndirectedSSSP.NativeRegularFiberExecution
