import NativeAssignedExpandedTraversals
import NativeAssignedNativeZero

/-! A packet wholly over one old physical leaf has identically zero cost
in the actual expanded sheet. This removes all inverse micro-unit prices
for these packets, including prices between distinct copied identifiers. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedMicroPacketZero
open scoped NNReal
open NativeAdjacentBoundaries (edges)
open NativeAssignedAnchorShortcuts (dated)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open AffordablePlacement (Container)
open MarkTree (Site)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "page" => NativeAssignedInertAnchors.expanded q P D δ seed good δ.coe_nonneg large η micro np
local notation "H" => Handle q D
local notation "pool" => List.finRange f.roots.size
local notation "treeAt" => (Y).trees


open NativeSoftBodyPacketSites (Packet container tick)
open NativePhysicalReserveTable (embed subtree)
open NativeReserveMetricBounds (names span)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (anchor)
open OrderedCuts (original Location rank)
open NativeAssignedResidentContainers (atKey)
open NativeGraftPacketHosts (host)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeCertificateRestrictions (Node)
open NativeGraftInnerSources (Shape old)
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _=>0) (fun _=>0)
local notation "frames" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "road" => fun a b=>(NativeAssignedBatchRoads.reference out eps C cp a b).amount
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "empty" => ([] : List (Offer G pts))
local notation "oldRoad" => fun a b=>(adjacent base (buckets empty) a b).amount
local notation "traverse" => NativeAssignedPromotedSourceBills.traversal out eps C cp δ seed good δ.coe_nonneg large η micro
local notation "state" => NativeGraftCombinedRoster.state (NativeGraftPhysicalRouter.canonical q limit ε)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q (out.forest eps) clocks fit (D).shapes (D).positive


local notation "start" => NativeAssignedPromotedJobs.start q P D δ seed good δ.coe_nonneg large
local notation "wish" => NativeAssignedPromotedJobs.targets q P D δ seed good δ.coe_nonneg large η
local notation "source" => NativeAssignedNativeZero.sourceKey out eps C cp

private theorem single {t : NativeCappedForest.ClockTree} (c : Container t)
    (positive : CompleteNativeGrid.PositiveWidths t) (zero : c.height=0)
    (x y : Site t) (a : c.Holds x) (b : c.Holds y) : x=y := by
  induction c with
  | @here t =>
    cases t with
    | vertex => cases x;cases y;rfl
    | join l w r => change w=0 at zero;exact False.elim (positive.1.ne' zero)
  | left c ih =>
    cases x with
    | right => exact False.elim a
    | left x => cases y with
                | right => exact False.elim b
                | left y => exact congrArg Site.left (ih positive.2.1 zero x y a b)
  | right c ih =>
    cases x with
    | left => exact False.elim a
    | right x => cases y with
                 | left => exact False.elim b
                 | right y => exact congrArg Site.right (ih positive.2.2 zero x y a b)

private theorem owner {trees : Nat→NativeCappedForest.ClockTree} (ν : ℝ) (a : Location trees)
    (p : Position (trees a.tree)) (origin : anchor p=a.site) (lane : Fin 16) (i : Nat)
    (k : Packet (NativeLaneAnchors.tree ν (trees i))) (home : a.tree=i)
    (phase : (NativeLaneAnchors.lift ν p lane).tick=tick k) :
    atKey i (NativeGraftPacketHosts.unlane ν (trees i) (host k)) (original a) := by
  obtain ⟨j,x⟩:=a
  change j=i at home
  subst i
  have held:=NativeGraftPacketHosts.issued k (NativeLaneAnchors.lift ν p lane) phase
  rw [NativeLaneAnchors.lift_anchor,origin] at held
  exact (NativeAssignedResidentContainers.at_site j _ x).mpr (NativeGraftPacketHosts.lane ν _ x lane held)

private theorem free {B : Type} (fare : B→B→ℝ≥0) (xs : List B) (equal : ∀a∈xs,∀b∈xs,fare a b=0) : span fare xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail:=ih (fun b hb c hc=>equal b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))
    cases xs with
    | nil => rfl
    | cons b xs =>
      change fare a b+span fare (b::xs)=0
      rw [equal a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self),tail,zero_add]

variable (i : Fin f.roots.size) (k : Packet (NativeLaneAnchors.tree micro ((first).trees i.val)))
local notation "before" => NativeGraftPacketHosts.unlane micro ((first).trees i.val) (host k)
local notation "rows" => NativeAssignedPromotedSourceBills.selected out eps C cp δ seed good δ.coe_nonneg large η micro i.val (tick k)
local notation "paid" => NativeMixedFrameBoundaries.packetCost road (frames i.val) (page i) k

theorem included (a : H) (entry : a∈rows) :
    a∈NativeMemoryJobs.roster q P D ∧ atKey i.val before (original (start a)) := by
  have one:=(List.mem_filter.mp entry).1
  have physical:=(List.mem_filter.mp one).1
  have test:=of_decide_eq_true (List.mem_filter.mp entry).2
  exact ⟨(NativeMemoryJobs.physicalRoster_perm q P D).mem_iff.mp physical,
    owner micro (start a) (wish a).position (wish a).source (NativeLaneAnchors.code a) i.val k test.1 test.2⟩

theorem actual (zero : (before).height=0) : paid=0 := by
  have cheap (a : H) (ha : a∈rows) (b : H) (hb : b∈rows) : road a b=0 := by
    obtain ⟨ar,x,ax,atX⟩:=included out eps C cp δ η i k a ha
    obtain ⟨br,y,by_,atY⟩:=included out eps C cp δ η i k b hb
    have h:=single before ((first).widths i) zero x y ax by_
    have same : original (start a)=original (start b) := atX.trans ((congrArg (fun t=> (i.val,rank t)) h).trans atY.symm)
    have left:=(Bool.and_eq_true_iff.mp ((NativeMemoryJobs.roster_exact q P D a).mp ar).2).1
    have right:=(Bool.and_eq_true_iff.mp ((NativeMemoryJobs.roster_exact q P D b).mp br).2).1
    unfold NativeAssignedPromotedJobs.start at same
    rw [NativeAssignedRegularExecution.installed] at same
    have native : source a=source b := NativeAssignedRegularCoverage.original_keys q P D δ seed good δ.coe_nonneg large
      (NativeMemoryCopies.drop a) (NativeMemoryCopies.drop b) left right same
    exact NativeAssignedNativeZero.stationary out eps C cp a b ar br native
  rw [NativeAssignedExpandedPackets.price]
  unfold NativeAssignedPromotedPackets.weighted
  rw [NativeAssignedPromotedRoster.names]
  change (span road rows:ℝ)/_=0
  rw [free road rows cheap,NNReal.coe_zero,zero_div]

end UndirectedSSSP.NativeAssignedMicroPacketZero
