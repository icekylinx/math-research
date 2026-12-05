import NativeAssignedMountedBridgeSources
import NativeAssignedFrameSeamOrigins
import NativeAssignedRootResidents

/-! The two original endpoints of every nonstationary expanded edge are inside
one old mounted container whose unit equals the actual denominator. The proof
recovers the regular and native placements even for inert endpoints. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedSeamCarriers
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
open NativeGraftInnerSources (Shape old)
open NativeCertificateRestrictions (Node)
open NativeSoftBodyPacketSites (Packet container tick)
open NativeGraftPacketHosts (host)
open NativePhysicalReserveTable (subtree embed)
open NativeReserveMetricBounds (names span)
open NativeRetimeMixedService (adjacent buckets)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
variable (fees : Fees q ε) (f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "good" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "mp" => NativeMemoryRegistration.micro_positive q
local notation "first" => NativeAssignedRegularExecution.family q P D ε 0 good ε.coe_nonneg guard (fun _ => 0) (fun _ => 0)
local notation "frames" => NativeAssignedPromotedJobs.frames q P D ε 0 good ε.coe_nonneg guard η micro
local notation "Y" => (NativeAssignedMountedService.configuration fees f eps η).family
local notation "page" => NativeAssignedInertAnchors.expanded q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "key" => fun a : H => old q (NativeAssignedMountedOrigins.origin fees f eps a)
local notation "lanes" => fun i : Fin f.roots.size => NativeLaneAnchors.tree micro ((first).trees i.val)

local notation "start" => NativeAssignedPromotedJobs.start q P D ε 0 good ε.coe_nonneg guard
local notation "atOld" => NativeAssignedMountedOrigins.location fees f eps

open NativeAssignedResidentContainers (atKey)
open NativeScopedPlacements (anchor)
open NativeLaneAnchors (code point)
open NativePlateauFrameHosts (lift)
open NativeGraftPacketHosts (unlane)
open NativePlateauHosts (promote)
open OrderedCuts (rank original)
open MarkTree (Site)
open AffordablePlacement (Container)
local notation "middle" => NativeAssignedFirstFixedRoots.middle q P D ε 0 good ε.coe_nonneg guard
local notation "wish" => NativeAssignedPromotedJobs.targets q P D ε 0 good ε.coe_nonneg guard η
local notation "fields" => NativeAssignedRegularForest.frame D (NativeFiberJobs.source q 0) (NativeGroupedSolve.geometry q P) ε P.guard good ε.coe_nonneg guard
local notation "treeEq" => NativeAssignedFirstFixedRoots.physical_eq q P D ε 0 good ε.coe_nonneg guard
local notation "edge" => NativeAdjacentBoundaries.edges
local notation "carry" => NativeAssignedAnchorCoordinates.along micro

def Contains (i : Fin f.roots.size) (d : Container ((first).trees i.val)) (a : H) :=
  atKey i.val d (original (start a)) ∨ atKey i.val d (original (middle a))

theorem carrier (i : Fin f.roots.size) (c : Container (lanes i)) (x : Site ((Y).trees i.val)) (a : H)
    (some_ : page i x=some a) (where_ : (lift (frames i.val) c).Holds x) :
    Contains fees f eps i (unlane micro ((first).trees i.val) c) a := by
  let z := NativeLaneAnchors.lift micro (wish a).position (code a)
  have fixed : anchor z=point micro (start a).site (code a) := by
    rw [show anchor z=point micro (anchor (wish a).position) (code a) from NativeLaneAnchors.lift_anchor ..,(wish a).source]
  have resides := (NativeAssignedResidentContainers.at_site i.val (lift (frames i.val) c) x).mpr where_
  rcases NativeAssignedInertAnchors.positions q P D ε 0 good ε.coe_nonneg guard η micro mp i x a some_ with cb|prior|raw
  · exact .inl (NativeAssignedFrameSeamOrigins.laneKey micro i.val c (start a) (code a)
      (NativeAssignedResidentContainers.move_key frames i.val c (carry (start a) (code a)) z fixed (cb.symm ▸ resides)))
  · exact .inl (NativeAssignedFrameSeamOrigins.laneKey micro i.val c (start a) (code a)
      ((NativeAssignedResidentContainers.embedded_key frames i.val c (carry (start a) (code a))).mp (prior.symm ▸ resides)))
  · exact .inr (NativeAssignedFrameSeamOrigins.laneKey micro i.val c (middle a) (code a)
      ((NativeAssignedResidentContainers.embedded_key frames i.val c (carry (middle a) (code a))).mp (raw.symm ▸ resides)))

theorem frames_paid (i : Fin f.roots.size) : NativeAssignedFrameSeamOrigins.Priced (frames i.val) (page i) := by
  intro k e h
  let c := container (frames i.val) k
  have tape := NativeAssignedExpandedPackets.tape q P D ε 0 good ε.coe_nonneg guard η micro mp i k
  have member := (congrArg (fun tag => e∈edge (subtree c) tag) tape).mp h
  exact NativeAssignedPromotedPackets.unit q P D ε 0 good ε.coe_nonneg guard η micro mp i k e member

theorem pair (i : Fin f.roots.size) (e) (seen : e∈edge ((Y).trees i.val) (page i)) :
    ∃d : Container ((first).trees i.val),Contains fees f eps i d e.2.1 ∧ Contains fees f eps i d e.2.2 ∧
      (0<d.height → d.height=e.1) := by
  obtain ⟨c,fee,x,y,left,right,atA,atB⟩ := NativeAssignedFrameSeamOrigins.frame (frames i.val) (page i)
    (frames_paid fees f eps η i) e seen
  exact ⟨unlane micro _ c,carrier fees f eps η i c x _ left atA,carrier fees f eps η i c y _ right atB,
    fun h => (NativeAssignedFrameSeamOrigins.laneHeight _ micro c h).trans fee.symm⟩

private theorem project {t u : NativeCappedForest.ClockTree} (f : NativeRegularExtremes.Frame t)
    (eq : u=f.tree) (plain : NativePlateauFrameHosts.Flat f) (i : Nat) (d : Container u) (positive : 0<d.height) :
    ∃c : Container t,d.height=c.height ∧ ∀xy,atKey i d xy →
      atKey i (NativeAssignedResidentContainers.transfer eq.symm (lift f c)) xy := by
  cases eq
  obtain ⟨c,unit,zone⟩ := NativePlateauFrameHosts.origin f plain d positive
  refine ⟨promote c,unit.trans (NativePlateauHosts.retained c).symm,?_⟩
  rintro _ ⟨x,inside,rfl⟩
  exact ⟨x,zone ▸ NativePlateauHosts.holds d x inside,rfl⟩

private theorem equals (a b : H) (same : original (atOld a)=original (atOld b)) : key a=key b := by
  let decode := fun loc : OrderedCuts.Location (D).trees => old q (NativeShadowGroups.embed q
    (((NativeMountedMemorySlotBounds.label fees f eps loc).map Prod.fst).getD
      (NativeMemoryCertificateOrigins.defaultVertex (q:=q))))
  exact congrArg decode (NativeMarkedFiberJobs.key_inj (D).trees same)

private theorem quiet (i : Fin f.roots.size) (d : Container ((first).trees i.val)) (off : ¬0<d.height)
    (a b : H) (active : NativeMemoryJobs.enabled q P D a=true) (also : NativeMemoryJobs.enabled q P D b=true)
    (one : Contains fees f eps i d a) (two : Contains fees f eps i d b) : key a=key b := by
  have uniq := NativeAssignedFrameSeamOrigins.leafKey ((first).widths i) d off i.val
  apply equals fees f eps a b
  rcases one with on|on <;> rcases two with other|other
  · exact NativeAssignedMountedRows.keys q P D ε 0 good ε.coe_nonneg guard a b
      (Bool.and_eq_true_iff.mp active).1 (Bool.and_eq_true_iff.mp also).1 (uniq _ _ on other)
  · exact NativeAssignedFirstFixedRoots.old_source q P D ε 0 good ε.coe_nonneg guard a b (uniq _ _ on other)
  · exact (NativeAssignedFirstFixedRoots.old_source q P D ε 0 good ε.coe_nonneg guard b a (uniq _ _ other on)).symm
  · exact NativeAssignedFirstFixedRoots.fixed_source q P D ε 0 good ε.coe_nonneg guard a b (uniq _ _ on other)

theorem original (i : Fin f.roots.size) (e) (seen : e∈edge ((Y).trees i.val) (page i)) :
    key e.2.1=key e.2.2 ∨ ∃c : Container ((D).trees i.val),c.height=e.1 ∧
      atKey i.val c (OrderedCuts.original (atOld e.2.1)) ∧ atKey i.val c (OrderedCuts.original (atOld e.2.2)) := by
  obtain ⟨d,one,two,unit⟩ := pair fees f eps η i e seen
  by_cases positive : 0<d.height
  · have regular : NativePlateauFrameHosts.Flat (fields i.val) := by
      rw [NativeAssignedRegularCoverage.frame_exact]
      exact NativePlateauFrameHosts.assembled _ _
    obtain ⟨c,origin_,into⟩ := project (fields i.val) (congrFun (treeEq) i.val) regular i.val d positive
    have belongs (a : H) (at_ : Contains fees f eps i d a) : atKey i.val c (OrderedCuts.original (atOld a)) := by
      rcases at_ with moved_|fixed_
      · apply NativeAssignedRootResidents.first_moved q P D ε 0 good ε.coe_nonneg guard i.val c a
        exact into _ moved_
      · apply (NativeAssignedRootResidents.first_fixed q P D ε 0 good ε.coe_nonneg guard i.val c a).mp
        exact into _ fixed_
    exact .inr ⟨c,origin_.symm.trans (unit positive),belongs _ one,belongs _ two⟩
  · obtain ⟨x,y,rx,ry,_⟩ := NativeAssignedAnchorShortcuts.edge_sites _ _ e seen
    have left := (NativeAssignedMountedBridgeSources.home fees f eps η i x _ rx).1
    have right := (NativeAssignedMountedBridgeSources.home fees f eps η i y _ ry).1
    exact .inl (quiet fees f eps i d positive _ _ left right one two)

end UndirectedSSSP.NativeAssignedMountedSeamCarriers

