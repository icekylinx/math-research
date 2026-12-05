import NativePromotedBodyOrder

/-! Register the second-pass physical clock using plateau-promoted
sparse targets. Every copy uses its original root, role, slot and
sixteen-lane bank, and the promoted physical tree supplies both
the inverse handle names and the registered job instances. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativePromotedMemoryJobs
open NativeMemoryJobs (Forest Handle capacity roster enabled orderedRoster first firstFibers height start root_valid roster_exact orderedRoster_members)
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCappedForest (ClockTree)
open NativeMarkedFiberJobs (Anchors slots table live)
open NativeOldRegistration (Fibers)
open NativeCopiedRows (Copy)
open NativeMemoryCopies (drop visible)
open NativeMemoryTargets (copies oldCopies Target)
open NativeLaneForest (Request)
open NativeFiberJobs (Family)
open OrderedCuts (Location Hierarchy original)
open CompleteNativeGrid (PositiveWidths)


variable {n m N c k : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)

local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
abbrev targets (δ η : ℝ) := NativePromotedMemoryPlan.targets q p D δ η
abbrev request (δ η ν : ℝ) := NativePromotedMemoryPlan.requests q p D δ η ν

abbrev requests (δ ε ν : ℝ) := (orderedRoster q p D).map (request q p D δ ε ν)
abbrev frames (δ ε ν : ℝ) := NativePassiveForest.frames ν D.count (requests q p D δ ε ν)
abbrev trees (δ ε ν : ℝ) := NativeExtremeAnchors.trees' (frames q p D δ ε ν)

abbrev clock (δ ε ν : ℝ) (a : Handle q D) :=
  NativePassiveForest.physical ν D.count (requests q p D δ ε ν) (request q p D δ ε ν a)

def scope (δ ε : ℝ) (a : Handle q D) := AffordablePlacement.front ((targets q p D δ ε a).position.container)

def family (δ ε ν : ℝ) (positive : 0<ν) : Family q.addresses.size (2*capacity q D) D.count where
  trees := trees q p D δ ε ν
  fibers := NativeExtremeAnchors.fibers (frames q p D δ ε ν) (NativeLaneForest.anchors ν (NativeMemoryCopies.fibers (firstFibers q p D δ)))
  live := enabled q p D
  scope := scope q p D δ ε
  bottom := NativeMemoryCopies.bottom M
  clock := clock q p D δ ε ν
  names := NativeFiberNameIndex.inverse (trees q p D δ ε ν) D.count (fun a => original (clock q p D δ ε ν a))
    ((roster q p D).filter fun a => a.role.role.real)
  widths := fun i => (frames q p D δ ε ν i.val).positive
    (NativeLaneAnchors.positive _ positive ((first q p D δ i.val).positive (D.positive i)))

theorem unique (δ ε ν : ℝ) (a b : Handle q D) (ha : a∈roster q p D) (hb : b∈roster q p D)
    (equal : original (clock q p D δ ε ν a)=original (clock q p D δ ε ν b)) : a=b := by
  have onA := ((roster_exact q p D a).mp ha).2
  have onB := ((roster_exact q p D b).mp hb).2
  obtain ⟨prior,bank⟩ := NativePassiveForest.decode ν (start q p D δ) (targets q p D δ ε) (orderedRoster q p D)
    a b ((orderedRoster_members ..).mpr ha) ((orderedRoster_members ..).mpr hb) (root_valid q p D δ a onA) equal
  exact NativeRegularOrderedFrames.unique (NativeMemoryFirstRoster.order D) T δ D.names D.count D.fallback a b (Bool.and_eq_true_iff.mp onA).1
    (Bool.and_eq_true_iff.mp onB).1 prior bank

private theorem real_roster (a : Handle q D) (active : enabled q p D a=true) (real : NativeBaseJobs.real T a.role=true) :
    a∈(roster q p D).filter fun z => z.role.role.real := by
  obtain ⟨isReal,listed⟩ := Bool.and_eq_true_iff.mp real
  exact List.mem_filter.mpr ⟨(roster_exact q p D a).mpr ⟨(NativeRoles.ticket_iff ..).mpr
    (List.contains_iff_mem.mp listed),active⟩,isReal⟩

/-- The same concrete source pointer, retired bank, root and container
are used by the physical job template and by the registered row book. -/
def raw (δ ε ν : ℝ) (np : 0<ν) (sourceSlot : Fin (capacity q D)) :=
  NativeFiberJobs.raw q p (family q p D δ ε ν np) δ (NativeMemoryCopies.pack sourceSlot 0)

theorem handle (δ ε ν : ℝ) (np : 0<ν) (a : Handle q D) (active : enabled q p D a=true)
    (real : NativeBaseJobs.real T a.role=true) :
    let loc := clock q p D δ ε ν a
    let root : Fin D.count := ⟨loc.tree,root_valid q p D δ a active⟩
    NativeFiberJobs.handle (family q p D δ ε ν np) T root loc.site=some a := by
  intro loc root
  let X := family q p D δ ε ν np
  apply (NativeFiberJobs.handle_iff X T root loc.site a).mpr
  refine ⟨?_,active,real,rfl⟩
  apply NativeFiberNameIndex.finds
  · intro x hx y hy eq
    exact unique q p D δ ε ν x y (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 eq
  · exact real_roster q p D a active real
  · rfl

theorem registered_price (δ ε ν : ℝ) (np : 0<ν) (sourceSlot : Fin (capacity q D))
    (row : NativeCopiedRows.Registered (HardeningPipeline.edges q.numerical) (2*capacity q D)) :
    (raw q p D δ ε ν np sourceSlot).permits row=
      NativeOldRegistration.permits (NativeMemoryCopies.fibers (firstFibers q p D δ)) δ p.guard T row :=
  NativeLaneForest.permits ν (firstFibers q p D δ) (frames q p D δ ε ν) δ p.guard T row

private theorem side (v : Bool) {t : ClockTree} (c : AffordablePlacement.Container t) (x : MarkTree.Site t)
    (inside : c.Holds x) : NativePromotedMemoryPlan.side (NativePhysicalExtremes.extreme v c x inside)=some v := by
  induction c with
  | here => cases v <;> rfl
  | left c ih => cases x with
    | left x => exact ih x inside
    | right => contradiction
  | right c ih => cases x with
    | right x => exact ih x inside
    | left => contradiction

theorem lookup_position {t : ClockTree} (v : NativeVirtualTree.View t) (ord : BarrierOrder.HeightOrdered t)
    (x : MarkTree.Site v.tree) (a : ℝ) (first : Bool) (c : IndexedAffordablePlacement.Cache x) :
    NativePromotedMemoryPlan.placed (NativeBodyExtremes.lookup v ord x a first c).1=
      NativePromotedBodyTargets.lookup v ord x a first c := by
  unfold NativeBodyExtremes.lookup NativePromotedBodyTargets.lookup NativePromotedMemoryPlan.placed
  simp only [side]
  apply NativePromotedMemoryPlan.extreme_congr
  · exact congrArg NativePlateauHosts.promote (NativePhysicalExtremes.extreme_coords ..).1
  · exact NativeScopedPlacements.moved_anchor ..

theorem lookup (δ ε : ℝ) (a : Handle q D) (listed : a∈roster q p D) (body : Fin (geometry q p).bodyCount)
    (owned : ((T).get a.site).body=some body) {front : Bool} (mode : NativeMemoryTargets.direction a.role.role=some front) :
    let old := start q p D δ a
    let root : Fin D.count := ⟨old.tree,root_valid q p D δ a ((roster_exact q p D a).mp listed).2⟩
    ∃(v : NativeVirtualTree.View (NativeMemoryJobs.oldTrees q p D δ old.tree)) (y : MarkTree.Site v.tree),
      v.site y=old.site ∧ (targets q p D δ ε a).position=
        NativePromotedBodyTargets.lookup v (height q p D δ root) y (NativeMemoryTargets.budget M ε a)
          front (IndexedAffordablePlacement.prepare y) := by
  intro old root
  obtain ⟨v,y,atY,computed⟩ := NativeMemoryJobs.lookup q p D δ ε a listed body owned mode
  refine ⟨v,y,atY,?_⟩
  change (NativePromotedMemoryPlan.target _).position=_
  rw [NativePromotedMemoryPlan.target_position,computed,lookup_position]

end UndirectedSSSP.NativePromotedMemoryJobs
