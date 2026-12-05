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

private theorem old_rows {pick : Address N→Fin K} (chosen : Chosen q limit pick) :
    NativeGraftExteriorRows.Issued q (.mounted limit) pick := by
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
  obtain ⟨a,b,stored,tail,head,frozenA,frozenB⟩ :=
    NativeMountedMemoryDispatch.variant (fees) (f) positive 0 epsilon selected.1 route v legal launch
  let r := row oldRow a b (NativeMemoryLaunch.lane op.dispatch a launch)
  have kept : r∈NativeCopiedRows.register (ops) (raw).placement (raw).permits := by
    simpa only [r,equal] using stored
  have leftBand : tracks op.tail.role=true → read M r.tail=some v.band.tail := by
    simpa only [r,equal] using tail
  have rightBand : tracks op.head.role=true → read M r.head=some v.band.head := by
    simpa only [r,equal] using head
  refine ⟨a,b,NativeMemoryLaunch.lane op.dispatch a launch,kept,leftBand,rightBand,frozenA,frozenB,?_,?_,?_,?_⟩
  · intro how;rw [how];rfl
  · intro dest how;rw [how];rfl
  · exact NativeMemoryOperating.edge q P D delta epsilon delta.coe_nonneg (by norm_num [epsilon])
      (by norm_num [NativeRadialCompiler.parameters]) (NativeGraftWords.all_shapes q (.mounted limit) delta positive) 0 r kept
  · exact NativeMemoryOperating.frozen_edge q P D delta epsilon delta.coe_nonneg
      (by norm_num [NativeRadialCompiler.parameters]) (NativeGraftWords.all_shapes q (.mounted limit) delta positive) 0 r kept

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
    simpa only [left,right] using old

theorem live {pick : Address N→Fin K} (chosen : Chosen q limit pick) (a : Address N) :
    (layout q limit).placement.live (actual q limit pick a)=true :=
  NativeAssignedMountedObservations.live (fees) (f) positive epsilon chosen a

theorem native_read {pick : Address N→Fin K} (chosen : Chosen q limit pick) (a : Address N) :
    read M (actual q limit pick a)=some (NativeBodyMemory.native M a.site) :=
  NativeGraftEmitter.native_read q (.mounted limit) (legacy q limit chosen) a

end UndirectedSSSP.NativeAssignedGraftChoice
