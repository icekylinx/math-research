import NativeAssignedExpandedOwnerBills
import NativeAssignedMountedForkPaths

/-! Recover a stable source-shell fork for every nonzero group in the actual expanded packet bill. Its complete path agrees with the native owner after both physical callback ceilings. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedMountedOwnerPaths
open scoped NNReal BigOperators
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

open NativeMixedFrameBoundaries (packetCost packets bridges)
open NativeGraftPacketHosts (host)
local notation "targets" => NativeAssignedPromotedOwners.Owns q P D δ seed good δ.coe_nonneg large η
variable (i : Fin f.roots.size)
local notation "lanes" => NativeLaneAnchors.tree micro ((first).trees i.val)
local notation "group" => NativeAssignedPromotedPacketAccounts.entries out eps C cp δ η i
local notation "active" => NativeAssignedOwnedProgram.owners ((D).trees i.val)
local notation "due" => packetCost road (frames i.val) (page i)
local notation "prior" => packetCost oldRoad (frames i.val) (label i)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "treeOf" => NativeGraftCombinedForest.tree bank
local notation "selected" => NativeAssignedPromotedSourceBills.selected out eps C cp δ seed good δ.coe_nonneg large η micro

open NativeBufferedHostOwners (Tagged erase)
open NativePreplacementGraft (clock patch shell)
open NativeMemoryGraft (install)
open NativeGraftPlateauOrigins (Fork whereAt width Contains)
open NativeAssignedStableForks (Stable)
open NativeGraftContainerOrigins (address)
open NativeZeroGraft (plain item)
open NativeRetimePayment (forward)
open NativePreplacementPortPaths (shape)
open NativePlateauHosts (promote)
local notation "one" => NativeGraftedNames.book f.roots[i]
local notation "field" => NativeBufferedScaleSlots.slots bank C cp
local notation "dir" => NativeInnerScaleSlots.directory bank C cp
local notation "units" => patch bank dir
local notation "shapeAt" => shell bank field
local notation "trees" => NativeBufferedHostOwners.run q limit
local notation "roster" => NativeMemoryJobs.orderedRoster q P D
local notation "sourceAt" => fun a => (NativeMemoryCertificateOrigins.raw out eps (copy a)).getD
  (NativeMemoryCertificateOrigins.defaultVertex (q:=q))
local notation "owns" => NativeAssignedPromotedOwners.Owns q P D δ seed good δ.coe_nonneg large η

def Receipt (c : Container ((D).trees i.val)) : Prop :=
  ∃t∈trees,∃raw : erase t=(one).root.raw,∃f0 : Fork units (shapeAt t),
    Stable f0 ∧ width f0=c.height ∧ address (whereAt f0 none)=address c ∧
    ∀a∈roster,owns i.val c a→
      ∃x : Site (plain (one).root.shell),NativeShadowGroups.embed q (sourceAt a)∈(item (one).root.shell x).raw.leaves ∧
        let placed := forward (shape (NativePreplacementGraft.root_matches bank C cp eps (one).root t raw (f.member i))) x
        ∃z : Site (units (item (shapeAt t) placed)),OrderedCuts.rank z=OrderedCuts.rank ((item (one).root.shell x).site (sourceAt a)) ∧
          Contains f0 placed z

private theorem liftFacts {t u : NativeCappedForest.ClockTree} (eq : t=u) (c : Container t) :
    (eq ▸ c : Container u).height=c.height ∧ address (eq ▸ c : Container u)=address c ∧
    (promote c=c→promote (eq ▸ c : Container u)=eq ▸ c) := by cases eq;exact ⟨rfl,rfl,id⟩

theorem funded (c : Container ((D).trees i.val)) (positive : 0<c.height) (a : H) (ownsA : owns i.val c a) :
    NativeAssignedPromotedSourceCover.Coincident out eps C cp δ η i c ∨ Receipt out eps C cp δ η i c := by
  have norm := NativeAssignedOwnedProgram.normalized out eps C cp δ η i ownsA
  obtain ⟨t,present,raw,eq,all⟩ := NativeAssignedPromotedSourceCover.mounted out eps C cp δ η i c
  obtain ⟨fee,path,stable⟩ := liftFacts eq c
  rcases NativeAssignedMountedForkPaths.support bank eps C cp fees one t raw (f.member i) (eq ▸ c)
    (fee ▸ positive) (stable norm) with ⟨u,single⟩|⟨f0,normal,unit,loc,support⟩
  · refine .inl ⟨t,present,raw,u,?_⟩
    intro b listed owned
    obtain ⟨x,inside,on⟩ := all b listed owned
    exact ⟨x,inside,single x _ on⟩
  · refine .inr ⟨t,present,raw,f0,normal,unit.trans fee,loc.trans path,?_⟩
    intro b listed owned
    obtain ⟨x,inside,on⟩ := all b listed owned
    exact ⟨x,inside,support x _ on⟩

theorem actual (c : Container ((D).trees i.val)) (positive : 0<c.height) :
    ((group c).map due).sum=0 ∨ Receipt out eps C cp δ η i c := by
  classical
  by_cases exists_ : ∃k,k∈group c
  swap
  · left
    rw [List.eq_nil_iff_forall_not_mem.mpr (fun k h=>exists_ ⟨k,h⟩)]
    rfl
  obtain ⟨k,hk⟩:=exists_
  obtain ⟨a,_,on⟩:=of_decide_eq_true (List.mem_filter.mp hk).2
  rcases funded out eps C cp δ η i c positive a on with free|bill
  · left
    apply List.sum_eq_zero
    intro amt saved
    obtain ⟨p,seen,rfl⟩:=List.mem_map.mp saved
    obtain ⟨b,member,owned⟩:=of_decide_eq_true (List.mem_filter.mp seen).2
    have every := (NativeAssignedPromotedHostDebits.shared out eps C cp δ η i p c positive b member owned).2
    have zero := NativeAssignedPromotedHostDebits.zero_price out eps C cp δ η i p empty (fun x hx y hy=>
      NativeAssignedPromotedSourceCover.coincident_coordinates out eps C cp δ η i c free x y
        (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i p x hx).1
        (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i p y hy).1 (every x hx) (every y hy))
    exact le_antisymm ((NativeAssignedExpandedTraversals.comparison out eps C cp δ η i p).trans_eq zero)
      (NativeAssignedExpandedOwnerBills.nonnegative out eps C cp δ η i p)
  · exact .inr bill

end UndirectedSSSP.NativeAssignedMountedOwnerPaths
