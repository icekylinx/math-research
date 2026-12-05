import NativeAssignedPromotedOwners
import NativeAssignedPromotedRoster

/-! Recover the container of an issued final packet from its physical
tick. A populated packet has a moved request. Its container is exactly
the lane image of that request's promoted sparse host, so all its members
have the same owner regardless of their source body or direction. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeAssignedPacketHosts
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position extreme fixed)
open NativeSoftBodyPacketSites (Packet tick)
open NativeGraftPacketHosts (host unlane)
open NativePromotedMemoryPlan (side placed laneNode)
open NativePlateauHosts (promote)
open NativeScopedPlacements (anchor)
open AffordablePlacement (Container span)
open MarkTree (Site)

theorem matching {t : ClockTree} (packet : Packet t) (x : Position t) (eq : x.tick=tick packet) :
    x.container=host packet ∧ (side x).isSome=true := by
  induction packet with
  | @first l r w =>
    cases x with
    | first => exact ⟨rfl,rfl⟩
    | last => change span l+span r+3=0 at eq;omega
    | left x => change x.tick+1=0 at eq;omega
    | right x => change x.tick+span l+2=0 at eq;omega
  | @last l r w =>
    cases x with
    | last => exact ⟨rfl,rfl⟩
    | first => change 0=span l+span r+3 at eq;omega
    | left x => change x.tick+1=span l+span r+3 at eq;have := x.fits;omega
    | right x => change x.tick+span l+2=span l+span r+3 at eq;have := x.fits;omega
  | @left l r w p ih =>
    cases x with
    | first => change 0=tick p+1 at eq;omega
    | last => change span l+span r+3=tick p+1 at eq;have := NativeSoftBodyPacketSites.bound p;omega
    | right x => change x.tick+span l+2=tick p+1 at eq;have := NativeSoftBodyPacketSites.bound p;omega
    | left x =>
      obtain ⟨same,mode⟩ := ih x (Nat.add_right_cancel eq)
      exact ⟨congrArg Container.left same,mode⟩
  | @right l r w p ih =>
    cases x with
    | first => change 0=tick p+span l+2 at eq;omega
    | last => change span l+span r+3=tick p+span l+2 at eq;have := NativeSoftBodyPacketSites.bound p;omega
    | left x => change x.tick+1=tick p+span l+2 at eq;have := x.fits;omega
    | right x =>
      obtain ⟨same,mode⟩ := ih x (Nat.add_right_cancel (Nat.add_right_cancel eq))
      exact ⟨congrArg Container.right same,mode⟩

private theorem fixed_side {t : ClockTree} (x : Site t) : side (fixed x)=none := by induction x <;> first | rfl | assumption

private theorem lifted_side {t : ClockTree} (x : Position t) (ν : ℝ) (k : Fin 16) :
    side (NativeLaneAnchors.lift ν x k)=side x := by
  induction x generalizing ν with
  | original => exact fixed_side _
  | first | last => rfl
  | left x ih | right x ih => exact ih _

private theorem exposed {t : ClockTree} (x : Position t) (ν : ℝ) (k : Fin 16) (moved : (side x).isSome=true) :
    (NativeLaneAnchors.lift ν x k).container=laneNode ν x.container := by
  induction x generalizing ν with
  | original => contradiction
  | first | last => rfl
  | left x ih => exact congrArg Container.left (ih _ moved)
  | right x ih => exact congrArg Container.right (ih _ moved)

private theorem on_anchor {t : ClockTree} (x : Position t) : x.container.Holds (anchor x) := by
  induction x with
  | original | first | last => trivial
  | left x ih | right x ih => exact ih

theorem unlane_node {t : ClockTree} (ν : ℝ) (c : Container t) : unlane ν t (laneNode ν c)=c := by
  induction c generalizing ν with
  | @here t => cases t <;> rfl
  | left c ih => exact congrArg Container.left (ih _)
  | right c ih => exact congrArg Container.right (ih _)

theorem at_packet {t : ClockTree} (ν : ℝ) (x : Position t) (k : Fin 16) (packet : Packet (NativeLaneAnchors.tree ν t))
    (eq : (NativeLaneAnchors.lift ν (placed x) k).tick=tick packet) :
    (side x).isSome=true ∧ host packet=laneNode ν (promote x.container) := by
  obtain ⟨same,mode⟩ := matching packet _ eq
  rw [lifted_side] at mode
  have top := exposed (placed x) ν k mode
  unfold placed at mode top
  cases dir : side x with
  | none => rw [dir] at mode;rw [dir] at mode;contradiction
  | some b =>
    rw [dir] at top
    simp only at top
    refine ⟨rfl,same.symm.trans ?_⟩
    have at_ := (NativePhysicalExtremes.extreme_coords b (promote x.container) (anchor x) (NativePlateauHosts.holds _ _ (on_anchor x))).1
    simpa only [placed,dir] using top.trans (congrArg (laneNode ν) at_)

theorem price {t : ClockTree} (c : Container t) (positive : 0<c.height) (ν : ℝ) : (laneNode ν c).height=c.height := by
  induction c generalizing ν with
  | @here t =>
    cases t with
    | vertex => exact (lt_irrefl _ positive).elim
    | join => rfl
  | left c ih | right c ih => exact ih positive _

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle)
open NativeMarkedFiberJobs (slots)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (slot : Fin (slots D.count D.names)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (guard : 1≤p.guard)
  (η ν : ℝ)
local notation "F" => NativeAssignedRegularExecution.family q p D δ slot inside dp guard (fun _ => 0) (fun _ => 0)
local notation "base" => NativeAssignedPromotedJobs.sparse q p D δ slot inside dp guard η
local notation "req" => NativeAssignedPromotedJobs.request q p D δ slot inside dp guard η ν
local notation "start" => NativeAssignedPromotedJobs.start q p D δ slot inside dp guard
local notation "selected" => NativeAssignedPromotedRoster.selected q p D δ slot inside dp guard η ν

theorem actual (a : Handle q D) (packet : Packet (NativeLaneAnchors.tree ν ((F).trees (start a).tree)))
    (active : selected (start a).tree (tick packet) a=true) :
    (side (base a).position).isSome=true ∧ host packet=laneNode ν (promote (base a).position.container) := by
  apply at_packet ν (base a).position (NativeLaneAnchors.code a) packet
  have yes := (of_decide_eq_true active).2
  change (NativeLaneAnchors.lift ν (NativePromotedMemoryPlan.target _).position _).tick=_ at yes
  rw [NativePromotedMemoryPlan.target_position] at yes
  exact yes

end UndirectedSSSP.NativeAssignedPacketHosts
