import NativeAssignedInertAnchors
import NativeAssignedResidentContainers

/-! A positive old container survives at the same physical unit in the
actual final tree. Every registered callback, intermediate anchor or
original anchor appearing within that container comes from its old
subtree. This uses the real sparse promotion and the actual two pages. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedRootResidents
open MarkTree (Site)
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position fixed site)
open NativeScopedPlacements (anchor)
open OrderedCuts (rank original Location)
open NativeLaneAnchors (code point)
open NativeAssignedResidentContainers (framed laned atKey transfer)
open NativeAssignedAnchorCoordinates (along embed)
open AffordablePlacement (Container)
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster enabled)
open NativeFiberJobs (Family handle)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "start" => NativeAssignedPromotedJobs.start q p D δ seed inside dp large
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp large η
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "names" => (roster q p D).filter (fun a => a.role.role.real)
local notation "tag" => handle Y T

local notation "missing" => NativeFiberJobs.source q seed
local notation "G" => geometry q p
local notation "L" => NativeAssignedRegularForest.frame D missing G δ p.guard inside dp large
local notation "loc" => NativeAssignedRegularRegistration.whereAt D.names D.fallback missing
local notation "dir" => NativeAssignedRegularRegistration.direction D.names missing
local notation "fare" => NativeAssignedRegularRegistration.allowance D.names missing T δ
local notation "scan" => NativeAssignedRegularHooks.compile D.names D.fallback missing G δ p.guard inside dp large
local notation "law" => NativeAssignedRegularHooks.valid D.names D.fallback missing G δ p.guard inside dp large
local notation "pos" => NativeAssignedRegularPayments.nonnegative D.names missing G δ dp
local notation "move" => NativeAssignedRegularPlacement.motion loc fare dir scan law pos
local notation "drop" => NativeMemoryCopies.drop
local notation "source" => fun a : Handle q D=>NativeMarkedFiberJobs.location D.count D.names D.fallback (drop a)
local notation "firstEq" => NativeAssignedRegularExecution.installed q p D δ seed inside dp large (fun _=>0) (fun _=>0)


local notation "mid" => NativeAssignedFirstFixedRoots.middle q p D δ seed inside dp large
local notation "atNative" => NativeAssignedFirstFixedRoots.native q p D δ seed inside dp large η ν
local notation "oldAnchor" => NativeAssignedInertAnchors.prior q p D δ seed inside dp large η ν
local notation "moved" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp large η ν
local notation "page" => NativeAssignedInertAnchors.expanded q p D δ seed inside dp large η ν np
local notation "eqTrees" => NativeAssignedFirstFixedRoots.physical_eq q p D δ seed inside dp large

def firstRegion (i : Nat) (c : Container (D.trees i)) : Container ((first).trees i) :=
  transfer (congrFun (eqTrees).symm i) (framed (L i) c)
local notation "stage" => firstRegion q p D δ seed inside dp large

def region (i : Nat) (c : Container (D.trees i)) : Container (NativeExtremeAnchors.trees' frame i) :=
  framed (frame i) (laned ν (stage i c))
local notation "zone" => region q p D δ seed inside dp large η ν

theorem height (i : Nat) (c : Container (D.trees i)) (positive : 0<c.height) : (zone i c).height=c.height := by
  have firstHeight : (stage i c).height=c.height := by
    rw [firstRegion,NativeAssignedResidentContainers.transfer_height,NativeAssignedResidentContainers.height]
  rw [region,NativeAssignedResidentContainers.height,NativeAssignedResidentContainers.lane_height ν _ (by rwa [firstHeight]),firstHeight]

theorem first_moved (i : Nat) (c : Container (D.trees i)) (a : Handle q D)
    (found : atKey i (stage i c) (original (start a))) : atKey i c (original (source a)) := by
  rw [firstRegion,NativeAssignedResidentContainers.transferred] at found
  unfold NativeAssignedPromotedJobs.start at found
  rw [firstEq] at found
  let k:=NativeAssignedRegularRegistration.key (count:=D.count) D.names (drop a)
  have old : loc k=source a := NativeAssignedRegularRegistration.old_key D.names D.fallback missing (drop a)
  rw [←old]
  exact NativeAssignedResidentContainers.move_key L i c (loc k) (move k).position (NativeAssignedRegularGeometry.anchored (move k)) found

theorem first_fixed (i : Nat) (c : Container (D.trees i)) (a : Handle q D) :
    atKey i (stage i c) (original (mid a))↔atKey i c (original (source a)) := by
  rw [firstRegion,NativeAssignedResidentContainers.transferred,NativeAssignedFirstFixedRoots.middle,NativeAssignedFirstFixedRoots.cast_key]
  exact NativeAssignedResidentContainers.embedded_key L i c (source a)

theorem callback_from (i : Nat) (c : Container (D.trees i)) (a : Handle q D)
    (found : atKey i (zone i c) (original (moved a))) : atKey i c (original (source a)) := by
  let z:=NativeLaneAnchors.lift ν (wish a).position (code a)
  have atZ : anchor z=point ν (start a).site (code a) := by
    rw [show anchor z=point ν (anchor (wish a).position) (code a) from NativeLaneAnchors.lift_anchor ..,(wish a).source]
  have old:=NativeAssignedResidentContainers.move_key frame i (laned ν (stage i c)) (along ν (start a) (code a)) z atZ found
  exact first_moved q p D δ seed inside dp large i c a
    ((NativeAssignedResidentContainers.lane_key ν i (stage i c) (start a) (code a)).mp old)

theorem prior_from (i : Nat) (c : Container (D.trees i)) (a : Handle q D)
    (found : atKey i (zone i c) (original (oldAnchor a))) : atKey i c (original (source a)) := by
  have after:=(NativeAssignedResidentContainers.embedded_key frame i (laned ν (stage i c)) (along ν (start a) (code a))).mp found
  exact first_moved q p D δ seed inside dp large i c a
    ((NativeAssignedResidentContainers.lane_key ν i (stage i c) (start a) (code a)).mp after)

theorem original_at (i : Nat) (c : Container (D.trees i)) (a : Handle q D) :
    atKey i (zone i c) (original (atNative a))↔atKey i c (original (source a)) := by
  change atKey i (framed (frame i) _) (original (embed frame (along ν (mid a) (code a))))↔_
  rw [NativeAssignedResidentContainers.embedded_key,NativeAssignedResidentContainers.lane_key,first_fixed]

theorem actual (i : Fin D.count) (c : Container (D.trees i.val)) (x : Site ((Y).trees i.val)) (a : Handle q D)
    (read : page i x=some a) (resides : (zone i.val c).Holds x) : atKey i.val c (original (source a)) := by
  have here:=(NativeAssignedResidentContainers.at_site i.val (zone i.val c) x).mpr resides
  rcases NativeAssignedInertAnchors.positions q p D δ seed inside dp large η ν np i x a read with callback|prior|native
  · exact callback_from q p D δ seed inside dp large η ν i.val c a (callback.symm ▸ here)
  · exact prior_from q p D δ seed inside dp large η ν i.val c a (prior.symm ▸ here)
  · exact (original_at q p D δ seed inside dp large η ν i.val c a).mp (native.symm ▸ here)

end UndirectedSSSP.NativeAssignedRootResidents
