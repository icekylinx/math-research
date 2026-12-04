import NativeLaneForest
import NativeMemoryPlan
import NativeMemorySparsePlan
import NativePassiveForest
import NativePassiveRoster
import NativeCertificateCopyRoster

/-! A source-seeded, memory-lane job family for the actual quotient.
Registration uses old fibers, while each real or virtual pointer uses
the physical output of both successive placement passes. Actual J
dispatch uses the ID of its selected affordable container. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryJobs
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

structure Forest (n : Nat) where
  count : Nat
  trees : Nat → ClockTree
  names : Anchors n trees
  fallback : Location trees
  shapes : ∀ i : Fin count, Hierarchy (trees i.val)
  positive : ∀ i : Fin count, PositiveWidths (trees i.val)
  sourceCount : Nat
  source : (i : Nat)→MarkTree.Site (trees i)→Fin (sourceCount+1)
  preorder : List (Fin (sourceCount+1))
  complete : preorder.Perm (List.finRange (sourceCount+1))

variable {n m N c k : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)

local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
abbrev capacity := slots D.count D.names
abbrev Handle := Copy q.addresses.size (2*capacity q D)

def roster := copies M (oldCopies T D.count D.names)

def enabled (a : Handle q D) := live D.count D.names (drop a) && visible M a

theorem roster_exact (a : Handle q D) :
    a∈roster q p D ↔ a.role∈NativeRoles.tickets T ∧ enabled q p D a=true := by
  rw [roster,NativeMemoryTargets.copies_exact,NativeMemoryTargets.oldCopies_exact]
  simp [enabled,NativeMemoryCopies.drop,and_assoc]

abbrev first (δ : ℝ) := NativeRegularFiberExecution.frames T δ D.names
abbrev oldTrees (δ : ℝ) := NativeExtremeAnchors.trees' (first q p D δ)
abbrev start (δ : ℝ) (a : Handle q D) :=
  NativeRegularFiberExecution.clock T δ D.names D.count D.fallback (drop a)

theorem height (δ : ℝ) (i : Fin D.count) : BarrierOrder.HeightOrdered (oldTrees q p D δ i.val) :=
  NativeBodyExtremes.ordered ((first q p D δ i.val).ordered (D.shapes i))
    ((first q p D δ i.val).positive (D.positive i))

abbrev targets (δ ε : ℝ) :=
  NativeMemorySparsePlan.plan T M ε (start q p D δ) (roster q p D) (height q p D δ)

@[simp] theorem targets_exact (δ ε : ℝ) (a : Handle q D) :
    (targets q p D δ ε a).position=
      (NativeMemoryPlan.plan T M ε (start q p D δ) (roster q p D) (height q p D δ) a).position :=
  NativeMemorySparsePlan.position _ _ _ _ _ _ _

abbrev request (δ ε ν : ℝ) := NativeLaneForest.request ν (start q p D δ) (targets q p D δ ε)

def copySource (a : Handle q D) : Fin (D.sourceCount+1) :=
  let loc := NativeMarkedFiberJobs.location D.count D.names D.fallback (drop a)
  D.source loc.tree loc.site

def physicalRoster := NativeCertificateCopies.roster (copySource q D) (roster q p D) D.preorder

theorem physicalRoster_perm : (physicalRoster q p D).Perm (roster q p D) :=
  NativeCertificateCopyRoster.perm (copySource q D) (roster q p D) D.preorder
    (D.complete.nodup_iff.mpr (List.nodup_finRange _))
    (fun _ _ => D.complete.mem_iff.mpr (List.mem_finRange _))

abbrev orderedRoster := NativePassiveRoster.arrange G (physicalRoster q p D)

theorem orderedRoster_members (a : Handle q D) : a∈orderedRoster q p D ↔ a∈roster q p D :=
  (NativePassiveRoster.members G (physicalRoster q p D) a).trans (physicalRoster_perm q p D).mem_iff

abbrev requests (δ ε ν : ℝ) := (orderedRoster q p D).map (request q p D δ ε ν)
abbrev frames (δ ε ν : ℝ) := NativePassiveForest.frames ν D.count (requests q p D δ ε ν)
abbrev trees (δ ε ν : ℝ) := NativeExtremeAnchors.trees' (frames q p D δ ε ν)

abbrev clock (δ ε ν : ℝ) (a : Handle q D) :=
  NativePassiveForest.physical ν D.count (requests q p D δ ε ν) (request q p D δ ε ν a)

def scope (δ ε : ℝ) (a : Handle q D) := AffordablePlacement.front ((targets q p D δ ε a).position.container)

abbrev firstFibers (δ : ℝ) := NativeExtremeAnchors.fibers (first q p D δ) (table D.count D.names D.fallback)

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

theorem root_valid (δ : ℝ) (a : Handle q D) (on : enabled q p D a=true) : (start q p D δ a).tree<D.count :=
  (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback (drop a) (Bool.and_eq_true_iff.mp on).1).1

theorem unique (δ ε ν : ℝ) (a b : Handle q D) (ha : a∈roster q p D) (hb : b∈roster q p D)
    (equal : original (clock q p D δ ε ν a)=original (clock q p D δ ε ν b)) : a=b := by
  have onA := ((roster_exact q p D a).mp ha).2
  have onB := ((roster_exact q p D b).mp hb).2
  obtain ⟨prior,bank⟩ := NativePassiveForest.decode ν (start q p D δ) (targets q p D δ ε) (orderedRoster q p D)
    a b ((orderedRoster_members ..).mpr ha) ((orderedRoster_members ..).mpr hb) (root_valid q p D δ a onA) equal
  exact NativeLaneIdentity.unique T δ D.names D.count D.fallback a b (Bool.and_eq_true_iff.mp onA).1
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

theorem lookup (δ ε : ℝ) (a : Handle q D) (listed : a∈roster q p D) (body : Fin (geometry q p).bodyCount)
    (owned : ((T).get a.site).body=some body) {front : Bool} (mode : NativeMemoryTargets.direction a.role.role=some front) :
    let old := start q p D δ a
    let root : Fin D.count := ⟨old.tree,root_valid q p D δ a ((roster_exact q p D a).mp listed).2⟩
    ∃ (v : NativeVirtualTree.View (oldTrees q p D δ old.tree)) (y : MarkTree.Site v.tree),
      v.site y=old.site ∧
      (targets q p D δ ε a).position=
        (NativeBodyExtremes.lookup v (height q p D δ root) y (NativeMemoryTargets.budget M ε a)
          front (IndexedAffordablePlacement.prepare y)).1 := by
  intro old root
  obtain ⟨v,y,_,_,origin,_,found,_⟩ := NativeMemoryPlan.computes T M ε (start q p D δ) (roster q p D)
    (height q p D δ) a listed body owned root.isLt mode
  refine ⟨v,y,origin,?_⟩
  simpa only [targets_exact] using found

end UndirectedSSSP.NativeMemoryJobs
