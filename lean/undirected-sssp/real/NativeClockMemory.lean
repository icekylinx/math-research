import NativeClockBlueprint
import NativeMemoryRegistration

/-! Bind the persistent evaluator to the actual twice-relocated memory
jobs. Source, allowed rows, roots, handle locations, offsets and scoped
dispatch all come from the physical builder. A single original-tree pass
supplies the initial administrative forces. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeClockMemory

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry prepared)
open NativeMemoryJobs (Forest capacity Handle)
open NativeMemoryRegistration (raw)
open NativeCopiedRows (Copy)
open NativeClockBlueprint (Blueprint)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
variable (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D

theorem positive : ∀ j∈(L).jobs, CompleteNativeGrid.PositiveWidths j.original.tree :=
  fun j mem => NativeFiberJobs.positive q p _ _ _ j mem

def attach (reservoir : Nat → ℝ) (upper : Vector ℝ≥0 q.addresses.size)
    (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
    (positive : CompleteNativeGrid.PositiveWidths j.original.tree) : NativeClockJobs.Job H H :=
  let original := {j.original with force := fun _ a => NativeCalibratedWindows.roleForce (geometry q p) upper a.role}
  let clock := NativeClockBlueprint.build reservoir none 0 j.original.tree positive j.original.location.handle
  ⟨original,clock.shape⟩

theorem attached (reservoir : Nat → ℝ) (upper : Vector ℝ≥0 q.addresses.size)
    (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)
    (pos : CompleteNativeGrid.PositiveWidths j.original.tree) :
    let task := attach q p D reservoir upper j pos
    task.original.location=j.original.location ∧ task.original.handles=j.original.handles ∧
    NativeClockBlueprint.Licensed task.clock task.original.location.handle ∧
    (∀ book a,task.original.force book a=NativeCalibratedWindows.roleForce (geometry q p) upper a.role) :=
  ⟨rfl,rfl,(NativeClockBlueprint.build reservoir none 0 j.original.tree pos j.original.location.handle).honest,fun _ _ => rfl⟩

/-- The only numeric input per final join is its precomputed physical
reserve, indexed by the old root and the join's preorder slot. -/
def jobs (reservoir : Fin D.count → Nat → ℝ) : List (NativeClockJobs.Job H H) :=
  let upper := NativeCopiedCalibration.upper (prepared q p)
  (L).jobs.attach.map fun j => attach q p D (reservoir j.val.root) upper j.val (positive q p D δ ε slot _ j.property)

theorem registered (reservoir : Fin D.count → Nat → ℝ) :
    (jobs q p D δ ε slot reservoir).map (fun t => t.original.id)=
      (L).jobs.map (fun j => j.original.id) := by
  simp only [jobs,List.map_map]
  let original := fun j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count => j.original.id
  change (L).jobs.attach.map (original ∘ Subtype.val)=(L).jobs.map original
  rw [←List.map_map,List.attach_map_subtype_val]

def run (reservoir : Fin D.count → Nat → ℝ) :=
  NativeClockJobs.run (NativeCopiedReceipts.compiled L) (L).seeds (jobs q p D δ ε slot reservoir)
    (GraphForest.initial (A:=H) (L).source)

theorem sound (reservoir : Fin D.count → Nat → ℝ) :
    PhysicalBusiness.Sound (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source Copy.site
      (run q p D δ ε slot reservoir).book.physical :=
  NativeClockJobs.physical _ _ _ _ _ (PhysicalBusiness.initial_sound _ _ _ (L).source rfl)

end UndirectedSSSP.NativeClockMemory
