import NativeMemoryRegistration
import NativeLanePointers

/-! Working prices in the actual full-memory quotient job book. Genuine
host wakes keep their first-adjustment price after moving H to its
highest compatible last group. Registered original edges, including
cross-body edges, use the real endpoint allowances of their two banks.
-/ 

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryOperating
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw prior)
open NativeCopiedRows (Copy Registered)
open NativeMemoryCopies (drop old)
open NativeMemoryTargets (Target direction)
open NativeEndpointMotion (Rear)
open NativeLanePointers (Pointer origin placed)
open NativeCappedForest (ClockTree)
open NativeOldRegistration (test)
open MarkTree (Site)
open OrderedCuts (original Hierarchy)
open NativePhysicalExtremes (fixed)
open NativeScopedPlacements (anchor)
variable {n m k : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "μ" => NativeMemoryRegistration.micro q
local notation "ops" => NativeRoles.operations E T p.guard

def pointer (δ ε : ℝ) (a : Handle q D) : Pointer (NativeMemoryJobs.oldTrees q p D δ) :=
  ⟨(NativeMemoryJobs.start q p D δ a).tree,(NativeMemoryJobs.targets q p D δ ε a).position,NativeLaneAnchors.code a⟩

theorem origin_eq (δ ε : ℝ) (a : Handle q D) :
    origin (pointer q p D δ ε a)=NativeMemoryJobs.start q p D δ a := by
  change OrderedCuts.Location.mk (NativeMemoryJobs.start q p D δ a).tree (anchor (NativeMemoryJobs.targets q p D δ ε a).position)=_
  rw [(NativeMemoryJobs.targets q p D δ ε a).source]

theorem allowance (δ ε : ℝ) (ep : 0≤ε) (a : Handle q D) :
    (pointer q p D δ ε a).position.container.height≤2*ε*NativeBodyMemory.radius G a.site := by
  have bounds := NativeMemoryRegistration.allowance q p D ε ep a
  apply le_trans _ bounds.2
  simp only [pointer,NativeMemoryJobs.targets_exact,NativeMemoryPlan.plan]
  split
  · exact NativeEndpointMotion.target_height _ _ _ _ _ bounds.1
  · exact (NativeEndpointMotion.fixed_height _).le.trans bounds.1

theorem stationary (δ ε : ℝ) (a : Handle q D) (mode : direction a.role.role=none) :
    (pointer q p D δ ε a).position=fixed (anchor (pointer q p D δ ε a).position) := by
  rw [show anchor (pointer q p D δ ε a).position=_ from (NativeMemoryJobs.targets q p D δ ε a).source]
  simp only [pointer,NativeMemoryJobs.targets_exact,NativeMemoryPlan.plan]
  split
  · rw [mode]; exact NativeEndpointMotion.target_fixed .. 
  · rfl

theorem rear (δ ε : ℝ) (a : Handle q D) (mode : direction a.role.role=some false) :
    Rear (anchor (pointer q p D δ ε a).position) (pointer q p D δ ε a).position := by
  rw [show anchor (pointer q p D δ ε a).position=_ from (NativeMemoryJobs.targets q p D δ ε a).source]
  simp only [pointer,NativeMemoryJobs.targets_exact,NativeMemoryPlan.plan]
  split
  · rw [mode]; exact NativeEndpointMotion.target_rear .. 
  · exact Or.inl rfl

abbrev currentRow := Registered (HardeningPipeline.edges q.numerical) (2*capacity q D)
def stripRow {v e c : Nat} {edges : NativeRoles.Edges v e} (r : Registered edges (2*c)) : Registered edges c :=
  ⟨r.ordinal,r.op,old r.fromSlot,old r.toSlot,old r.launchSlot⟩

abbrev strip (r : currentRow q D) : NativeMemoryRegistration.oldRow q D := stripRow r

private theorem launch_ok (r : currentRow q D) (fit : r.launchFits=true) : (strip q D r).launchFits=true := by
  cases how : r.op.dispatch <;>
    simp [strip,stripRow,Registered.launchFits,how] at fit ⊢ <;> exact decide_eq_true (congrArg old fit)

theorem unroll (δ ε : ℝ) (sourceSlot : Fin (capacity q D)) (r : currentRow q D)
    (registered : r∈NativeCopiedRows.register ops (raw q p D δ ε sourceSlot).placement (raw q p D δ ε sourceSlot).permits) :
    strip q D r∈NativeCopiedRows.register ops (prior q p D δ sourceSlot).placement (prior q p D δ sourceSlot).permits := by
  obtain ⟨number,onA,onB,launch,oldTest⟩ := (NativeCopiedRows.register_exact ..).mp registered
  refine (NativeCopiedRows.register_exact ..).mpr ⟨number,(Bool.and_eq_true_iff.mp onA).1,(Bool.and_eq_true_iff.mp onB).1,
    launch_ok q D r launch,?_⟩
  exact (NativeMemoryJobs.registered_price q p D δ ε μ (NativeMemoryRegistration.micro_positive q) sourceSlot r).symm.trans oldTest

private theorem apart (δ ε : ℝ) (r : currentRow q D) (onA : NativeMemoryJobs.enabled q p D r.tail=true)
    (onB : NativeMemoryJobs.enabled q p D r.head=true) :
    original (origin (pointer q p D δ ε r.tail))≠original (origin (pointer q p D δ ε r.head)) := by
  rw [origin_eq,origin_eq]
  exact NativeRegularOrderedFrames.original_distinct q p (NativeMemoryFirstRoster.order D) D.names D.count D.fallback δ (strip q D r)
    (Bool.and_eq_true_iff.mp onA).1 (Bool.and_eq_true_iff.mp onB).1

theorem first (δ ε : ℝ) (dp : 0≤δ) (guard : 1≤p.guard) (shape : ∀ i,Hierarchy (D.trees i))
    (sourceSlot : Fin (capacity q D)) (r : currentRow q D)
    (registered : r∈NativeCopiedRows.register ops (raw q p D δ ε sourceSlot).placement (raw q p D δ ε sourceSlot).permits) :
    test (NativeDelays.operation δ p.guard T r.op).work (NativeMemoryJobs.start q p D δ r.tail)
      (NativeMemoryJobs.start q p D δ r.head)=true :=
  NativeRegularOrderedPayments.operation q p (NativeMemoryFirstRoster.order D) D.names D.count D.fallback _ _ D.positive δ sourceSlot shape dp guard
    (strip q D r) (unroll q p D δ ε sourceSlot r registered)

/-- The actual two placements of every registered numbered row fit the
maximum of its working fee and the two radius allowances. -/
theorem edge (δ ε : ℝ) (dp : 0≤δ) (ep : 0≤ε) (guard : 1≤p.guard) (shape : ∀ i,Hierarchy (D.trees i))
    (sourceSlot : Fin (capacity q D)) (r : currentRow q D)
    (registered : r∈NativeCopiedRows.register ops (raw q p D δ ε sourceSlot).placement (raw q p D δ ε sourceSlot).permits) :
    test (max (NativeDelays.operation δ p.guard T r.op).work
      (max (2*ε*NativeBodyMemory.radius G r.tail.site) (2*ε*NativeBodyMemory.radius G r.head.site)))
      (NativeMemoryJobs.clock q p D δ ε μ r.tail) (NativeMemoryJobs.clock q p D δ ε μ r.head)=true := by
  obtain ⟨_,onA,onB,_,_⟩ := (NativeCopiedRows.register_exact ..).mp registered
  let id := (NativeMemoryJobs.start q p D δ r.tail).tree
  let i : Fin D.count := ⟨id,NativeMemoryJobs.root_valid q p D δ r.tail onA⟩
  have widths := (NativeMemoryJobs.first q p D δ id).positive (D.positive i)
  have ordered := (NativeMemoryJobs.first q p D δ id).ordered (D.shapes i)
  have paid := first q p D δ ε dp guard shape sourceSlot r registered
  rw [←origin_eq q p D δ ε r.tail,←origin_eq q p D δ ε r.head] at paid
  have nonnegative := NativeDelays.row_work_nonneg dp p.guard r.op.tail.role r.op.head.role
    ((T).get r.op.tail.site) ((T).get r.op.head.site) ((E).get r.op.id).weight (NativeDelays.cached_beta_nonneg G _)
  exact NativeLanePointers.paid (NativeMemoryJobs.frames q p D δ ε μ) (NativeMemoryRegistration.micro_positive q) _ _ widths ordered
    (apart q p D δ ε r onA onB) _ nonnegative paid _ _ (allowance q p D δ ε ep r.tail) (allowance q p D δ ε ep r.head)

/-- The tighter exact price on frozen E/hard to I/H rows survives even
when the working price is zero or much smaller than the sender radius. -/
theorem frozen_edge (δ ε : ℝ) (dp : 0≤δ) (guard : 1≤p.guard) (shape : ∀ i,Hierarchy (D.trees i))
    (sourceSlot : Fin (capacity q D)) (r : currentRow q D)
    (registered : r∈NativeCopiedRows.register ops (raw q p D δ ε sourceSlot).placement (raw q p D δ ε sourceSlot).permits)
    (fixedTail : direction r.tail.role.role=none) (lateHead : direction r.head.role.role=some false) :
    test (NativeDelays.operation δ p.guard T r.op).work (NativeMemoryJobs.clock q p D δ ε μ r.tail)
      (NativeMemoryJobs.clock q p D δ ε μ r.head)=true := by
  obtain ⟨_,onA,onB,_,_⟩ := (NativeCopiedRows.register_exact ..).mp registered
  let id := (NativeMemoryJobs.start q p D δ r.tail).tree
  let i : Fin D.count := ⟨id,NativeMemoryJobs.root_valid q p D δ r.tail onA⟩
  have paid := first q p D δ ε dp guard shape sourceSlot r registered
  rw [←origin_eq q p D δ ε r.tail,←origin_eq q p D δ ε r.head] at paid
  exact NativeLanePointers.incoming (NativeMemoryJobs.frames q p D δ ε μ) (NativeMemoryRegistration.micro_positive q) _ _
    ((NativeMemoryJobs.first q p D δ id).positive (D.positive i)) ((NativeMemoryJobs.first q p D δ id).ordered (D.shapes i))
    (apart q p D δ ε r onA onB) _ paid (stationary q p D δ ε r.tail fixedTail) (rear q p D δ ε r.head lateHead)

/-- A genuine host wake goes from a stationary hard bank to the actual
last H group. Its exact working price survives both adjustments. -/
theorem hook (δ ε : ℝ) (dp : 0≤δ) (shape : ∀i,Hierarchy (D.trees i))
    (wake : NativeRoles.Wake q.addresses.size) (generated : wake∈NativeRoles.wakes T)
    (j k : Fin (capacity q D))
    (host : NativeMarkedFiberJobs.live D.count D.names ⟨⟨wake.host,.hard⟩,j⟩=true)
    (guest : NativeMarkedFiberJobs.live D.count D.names ⟨⟨wake.guest,.late⟩,k⟩=true)
    (paid : test (NativeDelays.hook δ T wake).barrier
      ((NativeMarkedFiberJobs.table D.count D.names D.fallback).location ⟨wake.host,.hard⟩ j)
      ((NativeMarkedFiberJobs.table D.count D.names D.fallback).location ⟨wake.guest,.late⟩ k)=true) :
    let x := NativeMemoryCopies.lift (⟨⟨wake.host,.hard⟩,j⟩ : Copy q.addresses.size (capacity q D)) 0
    let y := NativeMemoryCopies.lift (⟨⟨wake.guest,.late⟩,k⟩ : Copy q.addresses.size (capacity q D)) 0
    test (δ*wake.beta) (NativeMemoryJobs.clock q p D δ ε μ x) (NativeMemoryJobs.clock q p D δ ε μ y)=true := by
  intro x y
  let a : Copy q.addresses.size (capacity q D) := ⟨⟨wake.host,.hard⟩,j⟩
  let z : Copy q.addresses.size (capacity q D) := ⟨⟨wake.guest,.late⟩,k⟩
  have dx : drop x=a := NativeMemoryCopies.drop_lift .. 
  have dy : drop y=z := NativeMemoryCopies.drop_lift ..
  have prior := NativeRegularOrderedPayments.hook q p (NativeMemoryFirstRoster.order D) D.names D.count D.fallback (fun _ => 0) (fun _ => 0)
    D.positive δ shape dp wake generated j k host guest paid
  change test (δ*wake.beta) (NativeRegularOrderedFrames.clock (NativeMemoryFirstRoster.order D) T δ D.names D.count D.fallback a)
    (NativeRegularOrderedFrames.clock (NativeMemoryFirstRoster.order D) T δ D.names D.count D.fallback z)=true at prior
  have saved : test (δ*wake.beta) (NativeMemoryJobs.start q p D δ x) (NativeMemoryJobs.start q p D δ y)=true := by
    simpa only [NativeMemoryJobs.start,dx,dy] using prior
  have separate : original (NativeMemoryJobs.start q p D δ x)≠original (NativeMemoryJobs.start q p D δ y) := by
    intro eq
    simp only [NativeMemoryJobs.start,dx,dy] at eq
    have orig := NativeRegularOrderedFrames.old_keys (NativeMemoryFirstRoster.order D) T δ D.names _ _ eq
    have nameA := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a host).2
    have nameZ := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback z guest).2
    rw [NativeMarkedFiberJobs.key_inj D.trees orig] at nameA
    have mismatch := congrArg (fun addr => addr.role) (Option.some.inj (nameA.symm.trans nameZ))
    contradiction
  let r := (NativeMemoryJobs.start q p D δ x).tree
  have bound : r<D.count := by
    change (NativeMarkedFiberJobs.location D.count D.names D.fallback (drop x)).tree<D.count
    rw [dx]
    exact (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback a host).1
  rw [←origin_eq q p D δ ε x,←origin_eq q p D δ ε y] at separate saved
  exact NativeLanePointers.incoming (NativeMemoryJobs.frames q p D δ ε μ) (NativeMemoryRegistration.micro_positive q) _ _
    ((NativeMemoryJobs.first q p D δ r).positive (D.positive ⟨r,bound⟩))
    ((NativeMemoryJobs.first q p D δ r).ordered (D.shapes ⟨r,bound⟩)) separate _ saved
    (stationary q p D δ ε x rfl) (rear q p D δ ε y rfl)

end UndirectedSSSP.NativeMemoryOperating
