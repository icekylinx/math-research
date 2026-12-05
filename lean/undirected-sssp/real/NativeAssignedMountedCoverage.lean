import NativeAssignedMountedRows

/-! Every live callback of the actual two-pass family occurs in the stored
name column of its own root, with its exact assigned rank. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedMountedCoverage
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster enabled orderedRoster roster_exact orderedRoster_members)
open NativeMemoryCopies (drop)
open NativeMarkedFiberJobs (slots live table)
open NativeFiberJobs (Family)
open NativeCappedForest (ClockTree)
open OrderedCuts (original Location)
open NativeCopiedRows (Copy Registered)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (slots D.count D.names)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "missing" => NativeFiberJobs.source q seed
local notation "oldFrames" => NativeAssignedRegularForest.frame D missing G δ p.guard inside dp large
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "first_eq" => NativeAssignedRegularExecution.installed q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)

variable (η ν : ℝ) (np : 0<ν)
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "point" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp large η ν

theorem named (a : Handle q D) (active : (Y).live a=true) (real : NativeBaseJobs.real (T) a.role=true) :
    ∃i : Fin D.count,∃x : MarkTree.Site ((Y).trees i.val),NativeFiberJobs.handle (Y) (T) i x=some a := by
  let root : Fin D.count := ⟨((point) a).tree,NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp large a active⟩
  refine ⟨root,((point) a).site,?_⟩
  apply (NativeFiberJobs.handle_iff (Y) (T) root ((point) a).site a).mpr
  refine ⟨?_,active,real,rfl⟩
  apply NativeFiberNameIndex.finds
  · intro x hx y hy eq
    exact NativeAssignedPromotedJobs.unique q p D δ seed inside dp large η ν x y (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 eq
  · obtain ⟨isReal,listed⟩ := Bool.and_eq_true_iff.mp real
    exact List.mem_filter.mpr ⟨(roster_exact q p D a).mpr ⟨(NativeRoles.ticket_iff ..).mpr (List.contains_iff_mem.mp listed),active⟩,isReal⟩
  · rfl

end UndirectedSSSP.NativeAssignedMountedCoverage
