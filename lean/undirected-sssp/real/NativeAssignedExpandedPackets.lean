import NativeAssignedInertAnchors
import NativeAssignedPromotedPackets
import NativeAssignedResidentContainers

/-! Inert original and intermediate anchors are fixed through the final
frame. Neither can enter a front or rear packet. Restriction of the actual
expanded page to each packet therefore gives the original callback tape,
in its original order and with its original multiplicities. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedExpandedPackets
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (fixed site)
open NativeSoftBodyPacketSites (Packet container)
open AffordablePlacement (Container)
open NativePhysicalReserveTable (embed subtree)
open NativeSoftBodyPassivePorts (banked)
open MarkTree (Site)
open OrderedCuts (rank Location original)
open NativeAssignedResidentContainers (atKey)
private theorem unbanked {t : ClockTree} (x : Site t) : banked (fixed x)=false := by
  induction x with
  | vertex => rfl
  | left _ ih | right _ ih => exact ih

theorem no_fixed {t : ClockTree} (f : Frame t) (p : Packet t) (x : Site t) :
    ¬(container f p).Holds (site f (fixed x)) := by
  intro held
  have tick:=(NativeSoftBodyPacketSites.contains p f _).mp held
  have chosen:=(NativeSoftBodyPacketSites.bits p _ tick).1
  rw [unbanked] at chosen
  contradiction

private theorem contained {t : ClockTree} (c : Container t) (x : Site (subtree c)) : c.Holds (embed c x) := by
  induction c with
  | here => trivial
  | left _ ih | right _ ih => exact ih x

private theorem excluded {trees : Nat→ClockTree} (f : ∀i,Frame (trees i)) (i : Nat) (p : Packet (trees i))
    (a : Location trees) (x : Site (subtree (container (f i) p)))
    (same : original (NativeAssignedAnchorCoordinates.embed f a)=(i,rank (embed (container (f i) p) x))) : False := by
  obtain ⟨j,y⟩:=a
  obtain ⟨home,num⟩:=Prod.mk.inj same
  change j=i at home
  subst i
  have eq : site (f j) (fixed y)=embed (container (f j) p) x := NativeFiberJobs.rank_injective _ num
  exact no_fixed (f j) p y (eq.symm ▸ contained (container (f j) p) x)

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


local notation "page" => NativeAssignedInertAnchors.expanded q p D δ seed inside dp large η ν np
local notation "mid" => NativeAssignedFirstFixedRoots.middle q p D δ seed inside dp large

theorem tape (i : Fin D.count) (k : Packet (NativeLaneAnchors.tree ν ((first).trees i.val))) :
    page i ∘embed (container (frame i.val) k)=tag i ∘embed (container (frame i.val) k) := by
  funext x
  let leaf:=embed (container (frame i.val) k) x
  change page i leaf=tag i leaf
  cases old : tag i leaf with
  | some a => exact NativeAssignedInertAnchors.callback q p D δ seed inside dp large η ν np i leaf a old
  | none =>
    cases found : page i leaf with
    | none => rfl
    | some a =>
      rcases NativeAssignedInertAnchors.labels q p D δ seed inside dp large η ν np i leaf a found with tagA|before|native
      · rw [old] at tagA;contradiction
      · exact False.elim (excluded frame i.val k (NativeAssignedAnchorCoordinates.along ν (start a) (NativeLaneAnchors.code a)) x before)
      · exact False.elim (excluded frame i.val k (NativeAssignedAnchorCoordinates.along ν (mid a) (NativeLaneAnchors.code a)) x native)

theorem price (fare : Handle q D→Handle q D→ℝ≥0) (i : Fin D.count)
    (k : Packet (NativeLaneAnchors.tree ν ((first).trees i.val))) :
    NativeMixedFrameBoundaries.packetCost fare (frame i.val) (page i) k=
      NativeAssignedPromotedPackets.weighted q p D δ seed inside dp large η ν np fare i k := by
  rw [←NativeAssignedPromotedPackets.exact_packet]
  unfold NativeMixedFrameBoundaries.packetCost
  exact congrArg (NativeAdjacentAllowance.bill fare (subtree (container (frame i.val) k)))
    (tape q p D δ seed inside dp large η ν np i k)

end UndirectedSSSP.NativeAssignedExpandedPackets
