import NativeAssignedMountedObservations
import NativeGraftEmitter

/-! The actual assigned/promoted mounted run and its common numbered choice.
The legacy witness describes the same selected old slots. Only its logical
row and band facts are reused; observations still belong to the configured run. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4800000
namespace UndirectedSSSP.NativeAssignedGraftChoice
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeMemoryJobs (capacity Handle)
open NativeRoles (Address)
open NativeCopiedRows (Registered)
open NativeMemoryCopies (row tracks read)
open NativeOldRegistration (base)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "fees" => NativeMemoryGraft.prices q delta
local notation "f" => NativeGraftedClocks.run q limit delta

abbrev forest := NativeGraftWords.forest q (.mounted limit) delta positive
abbrev configuration := NativeAssignedMountedService.configuration (fees) (f) positive epsilon
abbrev layout := NativeAssignedMountedService.layout (fees) (f) positive epsilon
abbrev Routing := NativeAssignedMountedService.Routing (fees) (f) positive epsilon
abbrev Chosen := NativeAssignedMountedObservations.Chosen (fees) (f) positive epsilon
abbrev actual := NativeAssignedMountedObservations.native (fees) (f) positive

local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => forest q limit
local notation "K" => capacity q D
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "raw" => NativeMemoryRegistration.raw q P D delta epsilon 0
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback

theorem common : ∃pick : Address N→Fin K,pick ⟨q.source,.hard⟩=0 ∧ Chosen q limit pick :=
  NativeAssignedMountedObservations.common (fees) (f) positive epsilon (by norm_num [epsilon])

private theorem tracked {r : NativeRoles.Role} (virtual : r.real=false) : tracks r=true := by
  cases r <;> simp_all [NativeRoles.Role.real,tracks]

private theorem movement (d : NativeMemoryJobs.Forest N) (shape : ∀i,OrderedCuts.Hierarchy (d.trees i))
    (r : NativeMemoryOperating.currentRow q d)
    (kept : r∈NativeCopiedRows.register (ops)
      (NativeMemoryRegistration.raw q P d delta epsilon 0).placement
      (NativeMemoryRegistration.raw q P d delta epsilon 0).permits) :
    NativeOldRegistration.test
      (max (NativeDelays.operation delta (P).guard T r.op).work
        (max (2*epsilon*NativeBodyMemory.radius G r.tail.site) (2*epsilon*NativeBodyMemory.radius G r.head.site)))
      (NativeMemoryJobs.clock q P d delta epsilon (NativeMemoryRegistration.micro q) r.tail)
      (NativeMemoryJobs.clock q P d delta epsilon (NativeMemoryRegistration.micro q) r.head)=true ∧
    (NativeMemoryTargets.direction r.tail.role.role=none →
      NativeMemoryTargets.direction r.head.role.role=some false →
      NativeOldRegistration.test (NativeDelays.operation delta (P).guard T r.op).work
        (NativeMemoryJobs.clock q P d delta epsilon (NativeMemoryRegistration.micro q) r.tail)
        (NativeMemoryJobs.clock q P d delta epsilon (NativeMemoryRegistration.micro q) r.head)=true) :=
  ⟨NativeMemoryOperating.edge q P d delta epsilon delta.coe_nonneg (by norm_num [epsilon])
      (NativeAssignedCalibratedJobs.guard_ok N) shape 0 r kept,
    NativeMemoryOperating.frozen_edge q P d delta epsilon delta.coe_nonneg
      (NativeAssignedCalibratedJobs.guard_ok N) shape 0 r kept⟩

private theorem old_rows {pick : Address N→Fin K} (chosen : Chosen q limit pick) :
    NativeGraftExteriorRows.Issued q (.mounted limit) pick := by
  dsimp only [NativeGraftExteriorRows.Issued,NativeGraftRegistration.variant,
    NativeGraftWords.forest,NativeMountedCopyMemory.run]
  intro id op selected reached v legal launch
  obtain ⟨route,left,right,_⟩ := chosen.2 (.original id op) selected reached
  change route.left=pick (base (base op.tail)) at left
  change route.right=pick (base (base op.head)) at right
  rw [NativeGraftLocations.base_base] at left right
  let oldRow : Registered E K := ⟨id,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
  have equal : NativeMountedMemoryDispatch.original (fees) (f) positive route=oldRow := by
    unfold NativeMountedMemoryDispatch.original
    rw [left,right]
    rfl
  have registered := NativeMountedMemoryDispatch.registered (fees) (f) positive 0 selected.1 route
  have initial : oldRow∈NativeCopiedRows.register (ops)
      (NativeMemoryRegistration.prior q P D delta 0).placement
      (NativeMemoryRegistration.prior q P D delta 0).permits := by
    simpa only [equal,forest,NativeGraftWords.forest,NativeMountedCopyMemory.run] using registered
  obtain ⟨a,b,kept,tail,head,frozenA,frozenB⟩ :=
    NativeMemoryLaunch.installed q P D delta epsilon 0 oldRow initial v legal launch
  let r := row oldRow a b (NativeMemoryLaunch.lane op.dispatch a launch)
  have moves := movement q D (NativeGraftWords.all_shapes q (.mounted limit) delta positive) r kept
  refine ⟨a,b,NativeMemoryLaunch.lane op.dispatch a launch,kept,tail,head,frozenA,frozenB,?_,?_,moves.1,moves.2⟩
  · intro how;rw [how];rfl
  · intro dest how;rw [how];rfl

theorem legacy {pick : Address N→Fin K} (chosen : Chosen q limit pick) :
    NativeGraftLowClocks.Chosen q (.mounted limit) pick := by
  have issued := old_rows q limit chosen
  refine ⟨chosen.1,issued,?_,?_⟩
  · intro id op selected reached j oa ob vx vy v legal passive launch
    obtain ⟨a,b,k,stored,left,right,_,_,ready,terminal,_,_⟩ := issued id op selected reached v legal launch
    refine ⟨a,b,k,stored,left (tracked vx),right (tracked vy),ready,terminal,?_⟩
    exact NativeMemoryPassiveVariants.actual q P D delta epsilon delta.coe_nonneg (by norm_num [delta])
      (by norm_num [epsilon]) (by norm_num [epsilon,delta]) (by norm_num [NativeRadialCompiler.parameters])
      (NativeGraftWords.all_shapes q (.mounted limit) delta positive) 0 _ stored j oa ob vx vy v legal passive left right
  · intro w selected reached
    obtain ⟨route,left,right,_⟩ := chosen.2 (.host w) selected reached
    change route.left=pick ⟨w.host,.hard⟩ at left
    change route.right=pick ⟨w.guest,.late⟩ at right
    have old := NativeMountedMemoryDispatch.host (fees) (f) positive 0 epsilon w selected.1 route
    dsimp only [NativeGraftRegistration.hook,NativeGraftWords.forest,NativeMountedCopyMemory.run]
    simpa only [left,right] using old

theorem live {pick : Address N→Fin K} (chosen : Chosen q limit pick) (a : Address N) :
    (layout q limit).placement.live (actual q limit pick a)=true :=
  NativeAssignedMountedObservations.live (fees) (f) positive epsilon chosen a

theorem native_read {pick : Address N→Fin K} (chosen : Chosen q limit pick) (a : Address N) :
    read M (actual q limit pick a)=some (NativeBodyMemory.native M a.site) :=
  NativeGraftEmitter.native_read q (.mounted limit) (legacy q limit chosen) a

end UndirectedSSSP.NativeAssignedGraftChoice
