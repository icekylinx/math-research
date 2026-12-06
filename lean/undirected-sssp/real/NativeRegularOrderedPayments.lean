import NativeRegularOrderedFrames

/-! First-placement execution and price preservation for an arbitrary
complete shared physical order. The installed row predicates still
read the original retained anchors, and the moved callbacks obey the
same working prices and host-hook prices. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRegularOrderedPayments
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

open NativeRegularOrderedFrames (Order frames after clock old_keys moveAs place transfer)

section Family
variable {n b : Nat} {trees : Nat → ClockTree} (order : Order trees)
  (data : Table n b) (ε : ℝ) (A : Anchors n trees) (count : Nat) (fallback : Location trees)

def family (scope : Copy n (slots count A) → Nat) (bottom : Copy n (slots count A) → ℝ)
    (widths : ∀ i : Fin count,PositiveWidths (trees i.val)) : NativeFiberJobs.Family n (slots count A) count where
  trees := after order data ε A
  fibers := NativeExtremeAnchors.fibers (frames order data ε A) (table count A fallback)
  live := live count A
  scope := scope
  bottom := bottom
  clock := clock order data ε A count fallback
  names := NativeFiberNameIndex.inverse (after order data ε A) count (fun a => original (clock order data ε A count fallback a)) (handles data count A)
  widths := fun i => (frames order data ε A i.val).positive (widths i)

end Family

variable {n m : Nat}
variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) {trees : Nat → ClockTree} (order : Order trees)
  (A : Anchors q.addresses.size trees) (count : Nat) (fallback : Location trees)
  (scope : Copy q.addresses.size (slots count A) → Nat) (bottom : Copy q.addresses.size (slots count A) → ℝ)
  (widths : ∀ i : Fin count,PositiveWidths (trees i.val)) (ε : ℝ) (start : Fin (slots count A))

local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "X" => family order T ε A count fallback scope bottom widths
abbrev program := NativeFiberJobs.layout q p X ε start
local notation "L" => program q p order A count fallback scope bottom widths ε start

theorem covers (a : Copy q.addresses.size (slots count A)) (active : live count A a=true)
    (present : NativeBaseJobs.real T a.role=true) : NativeCopiedAdmission.Covers L a := by
  let loc := location count A fallback a
  let current := clock order T ε A count fallback a
  let i : Fin count := ⟨loc.tree,(NativeMarkedFiberJobs.actual_mark A count fallback a active).1⟩
  have found : (X).names i current.site=some a := by
    apply NativeFiberNameIndex.finds
    · intro x hx y hy eq
      obtain ⟨lx,rx⟩ := (handles_exact T count A x).mp hx
      obtain ⟨ly,ry⟩ := (handles_exact T count A y).mp hy
      exact NativeMarkedFiberJobs.live_unique A count fallback T lx ly rx ry (old_keys order T ε A _ _ eq)
    · exact (handles_exact T count A a).mpr ⟨active,present⟩
    · rfl
  apply NativeFiberJobs.covers q p X ε start a i current.site
  exact (NativeFiberJobs.handle_iff X T i current.site a).mpr ⟨found,active,present,rfl⟩

/-- Exact old predicates still decide which physical triples enter the
new executor. The original physical ordinal, all three copy indices,
the live mask, and the root/container IDs stay available. -/
theorem permits_exact (row : Registered (HardeningPipeline.edges q.numerical) (slots count A)) :
    (L).permits row = NativeOldRegistration.permits (table count A fallback) ε p.guard T row :=
  NativeExtremeAnchors.permits_exact (frames order T ε A) (table count A fallback) ε p.guard T row

theorem operation (shape : ∀ i,Hierarchy (trees i)) (ep : 0≤ε) (large : 1≤p.guard)
    (row : Registered (HardeningPipeline.edges q.numerical) (slots count A))
    (registered : row∈NativeCopiedRows.register (NativeRoles.operations _ T p.guard) (L).placement (L).permits) :
    test (NativeDelays.operation ε p.guard T row.op).work (NativeFiberJobs.point X row.tail) (NativeFiberJobs.point X row.head)=true := by
  obtain ⟨issued,onA,onB,_,legal⟩ := (NativeCopiedRows.register_exact _ _ _ _).mp registered
  have old := (permits_exact q p order A count fallback scope bottom widths ε start row).symm.trans legal
  let command := NativeDelays.operation ε p.guard T row.op
  let ya := location count A fallback row.tail
  let yb := location count A fallback row.head
  change test command.barrier ya yb=true at old
  change test command.work (clock order T ε A count fallback row.tail) (clock order T ε A count fallback row.head)=true
  rw [place order T ε A count fallback row.tail onA,place order T ε A count fallback row.head onB]
  have allowances := NativeDelays.row_allowances ε p.guard row.op.tail.role row.op.head.role
    ((T).get row.tail.site) ((T).get row.head.site) ((HardeningPipeline.edges q.numerical).get row.op.id).weight
  change command.tailAllowance=_ ∧ command.headAllowance=_ at allowances
  rw [←allowances.1,←allowances.2]
  apply transfer (frames order T ε A) command.barrier command.work _ _ _ _ ya yb old
  exact fun i u v step => NativeRegularExtremes.operation G ε ep p.guard large (List.fst_mem_of_mem_zipIdx issued)
    (frames order T ε A i) (shape i) u v step

theorem hook (shape : ∀ i,Hierarchy (trees i)) (ep : 0≤ε) (wake : NativeRoles.Wake q.addresses.size)
    (generated : wake∈NativeRoles.wakes T) (j k : Fin (slots count A))
    (host : live count A ⟨⟨wake.host,.hard⟩,j⟩=true) (guest : live count A ⟨⟨wake.guest,.late⟩,k⟩=true)
    (old : test (NativeDelays.hook ε T wake).barrier ((table count A fallback).location ⟨wake.host,.hard⟩ j)
      ((table count A fallback).location ⟨wake.guest,.late⟩ k)=true) :
    test (ε*wake.beta) (NativeFiberJobs.point X ⟨⟨wake.host,.hard⟩,j⟩) (NativeFiberJobs.point X ⟨⟨wake.guest,.late⟩,k⟩)=true := by
  let x : Copy q.addresses.size (slots count A) := ⟨⟨wake.host,.hard⟩,j⟩
  let y : Copy q.addresses.size (slots count A) := ⟨⟨wake.guest,.late⟩,k⟩
  change test (ε*wake.beta) (clock order T ε A count fallback x) (clock order T ε A count fallback y)=true
  rw [place order T ε A count fallback x host,place order T ε A count fallback y guest]
  have hard : ((T).get wake.host).hard=true := by
    rw [NativeRoles.table_read]
    exact (NativeRoles.wake_host G wake generated).1
  have zero := NativeDelays.hard_radius_zero G wake.host hard
  change test _ (moveAs _ .fixed (ε*((T).get wake.host).radius) _) (moveAs _ .rear (ε*((T).get wake.guest).radius) _)=true
  rw [zero,NNReal.coe_zero,mul_zero]
  apply transfer (frames order T ε A) (NativeDelays.hook ε T wake).barrier (ε*wake.beta) _ _ _ _
    (location count A fallback x) (location count A fallback y) old
  exact fun i u v step => NativeRegularExtremes.hook G ε ep generated (frames order T ε A i) (shape i) u v step

end UndirectedSSSP.NativeRegularOrderedPayments
