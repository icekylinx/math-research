import NativeAssignedMountedOwnerPaths
import NativeAssignedZoneBudget
import NativeAssignedBuriedForks

/-! Debit each mounted atom packet group to the intrinsic normalized atom row, with the original pocket site and full path retained for global occurrence accounting. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAtomPacketRates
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

open NativeAssignedBuriedForks (buried prefix Exterior)
open NativeGraftedClocks (Zone)
local notation "ports" => NativeAssignedZoneBudget.ports bank C cp
local notation "claim" => NativeAssignedZoneBudget.issue bank C cp eps
local notation "K" => {k // k∈ports}

private theorem forwarded {A : Type*} {s t : NativeZeroGraft.Shell A} (match_ : NativePreplacementGraft.Matches s t)
    (x : Site (plain s)) : prefix (s:=t) (forward (shape match_) x)=prefix (s:=s) x := by
  induction match_ with
  | pocket => cases x;rfl
  | branch _ _ _ _ il ir =>
    cases x with
    | left x => exact congrArg (false :: ·) (il x)
    | right x => exact congrArg (true :: ·) (ir x)

private theorem physical {s : NativeZeroGraft.Shell (Zone bank)} (x v : Site (plain s))
    (d : Container (units (item s x))) (y : Site (units (item s v))) (orig : Zone bank)
    (same : item s v=orig) (a : NativeWideDefining.Vertex q)
    (rankEq : OrderedCuts.rank y=OrderedCuts.rank (orig.site a)) (on : Contains (buried s x d) v y) :
    item s x=orig ∧ d.Holds (forward (NativePreplacementGraft.patch_fit bank C cp eps (item s x)) ((item s x).site a)) := by
  obtain rfl := NativeAssignedBuriedForks.pocket s x v d y on
  subst orig
  have eq := NativeGraftRanks.injective _ (rankEq.trans (NativeRetimePayment.ordinal
    (NativePreplacementGraft.patch_fit bank C cp eps (item s x)) ((item s x).site a)).symm)
  exact ⟨rfl,eq ▸ (NativeAssignedBuriedForks.holds s x d y).mp on⟩

def Located (c : Container ((D).trees i.val)) (k : K) : Prop :=
  ∃x : Site (plain (one).root.shell),item (one).root.shell x=k.val.1 ∧ address c=prefix (s:=(one).root.shell) x++address k.val.2

def Outer (c : Container ((D).trees i.val)) : Prop :=
    ∃t∈trees,∃(_ : erase t=(one).root.raw),∃f0 : Fork units (shapeAt t),
      Exterior f0 ∧ Stable f0 ∧ width f0=c.height ∧ address (whereAt f0 none)=address c

theorem assigned (c : Container ((D).trees i.val)) (positive : 0<c.height)
    (a : H) (ha : a∈roster) (onA : owns i.val c a)
    (seat : NativeAssignedMountedOwnerPaths.Receipt out eps C cp δ η i c) :
    Outer out eps C cp i c ∨ ∃k : K,Located out eps C cp i c k ∧ k.val.2.height=c.height ∧
      ∀b∈roster,owns i.val c b→old q (NativeMemoryCertificateOrigins.origin out eps (copy b))∈(claim k).entry.node.tree.leaves := by
  obtain ⟨t,inside,raw,f0,fixed,unit,loc,all⟩:=seat
  rcases NativeAssignedBuriedForks.source f0 with exterior|⟨x,d,rfl⟩
  · exact .inl ⟨t,inside,raw,f0,exterior,fixed,unit,loc⟩
  let s := shapeAt t
  let z := item s x
  let rel := NativePreplacementGraft.root_matches bank C cp eps (one).root t raw (f.member i)
  have pos := NativeAssignedBuriedForks.intrinsic s x d
  have fee : d.height=c.height := pos.1.symm.trans unit
  have info (b : H) (listed : b∈roster) (owned : owns i.val c b) :
      ∃v : Site (plain (one).root.shell),item (one).root.shell v=z ∧ prefix (s:=(one).root.shell) v=prefix (s:=s) x ∧
      NativeShadowGroups.embed q (sourceAt b)∈z.raw.leaves ∧
      d.Holds (forward (NativePreplacementGraft.patch_fit bank C cp eps z) (z.site (sourceAt b))) := by
    obtain ⟨v,found,y,rankEq,on⟩:=all b listed owned
    have atX := NativeAssignedBuriedForks.pocket s x (forward (shape rel) v) d y on
    have seen := physical eps C cp x (forward (shape rel) v) d y (item (one).root.shell v)
      (NativePreplacementPortPaths.label rel v) (sourceAt b) rankEq on
    have path := (forwarded rel v).symm.trans (congrArg (prefix (s:=s)) atX)
    exact ⟨v,seen.1.symm,path,seen.1.symm ▸ found,seen.2⟩
  obtain ⟨v,name,path,_,_⟩:=info a ha onA
  have real := (one).root.kept (f.member i) v
  rw [name] at real
  let k : K := ⟨⟨z,d⟩,(NativeAssignedZoneBudget.listed bank C cp _).mpr ⟨real,fee ▸ positive,pos.2.mp fixed⟩⟩
  refine .inr ⟨k,⟨v,name,loc.symm.trans ((NativeAssignedBuriedForks.location s x d none).trans
    (congrArg (· ++address d) path.symm))⟩,fee,?_⟩
  intro b listed owned
  obtain ⟨_,_,_,inside,held⟩ := info b listed owned
  exact ((NativeAssignedZoneBudget.recorded bank C cp eps k).2.2.2.2 (sourceAt b) inside).mp held

theorem actual (c : Container ((D).trees i.val)) (positive : 0<c.height) :
    ((group c).map due).sum=0 ∨ Outer out eps C cp i c ∨
      ∃k : K,Located out eps C cp i c k ∧ ((group c).map due).sum≤4*NativeAssignedAtomReceipts.price (claim k) := by
  classical
  by_cases zero : ((group c).map due).sum=0
  · exact .inl zero
  right
  have nonempty : ∃p,p∈group c := by
    by_contra! absent
    have nil := List.eq_nil_iff_forall_not_mem.mpr absent
    exact zero (by rw [nil];rfl)
  obtain ⟨p,seen⟩:=nonempty
  obtain ⟨a,atA,owned⟩:=of_decide_eq_true (List.mem_filter.mp seen).2
  have listed := (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i p a atA).1
  have receipt := (NativeAssignedMountedOwnerPaths.actual out eps C cp δ η i c positive).resolve_left zero
  rcases assigned out eps C cp δ η i c positive a listed owned receipt with exterior|⟨k,location,fee,all⟩
  · exact .inl exterior
  obtain ⟨root,t,stored,u,same⟩ := NativeAssignedZoneBudget.route bank C cp eps k
  have covers (p : Packet lanes) (atP : p∈group c) (a : H) (ra : a∈selected i.val (tick p)) :
      old q (NativeMemoryCertificateOrigins.origin out eps (copy a))∈u.tree.leaves := by
    obtain ⟨b,hb,on⟩:=of_decide_eq_true (List.mem_filter.mp atP).2
    have lives := (NativeAssignedPromotedHostDebits.shared out eps C cp δ η i p c positive b hb on).2
    rw [same]
    exact all a (NativeAssignedPromotedHostDebits.seat out eps C cp δ η i p a ra).1 (lives a ra)
  have measured := NativeAssignedPromotedPacketAccounts.covered out eps C cp δ η i c empty positive stored u covers
  rw [same] at measured
  have cheap : ((group c).map due).sum≤((group c).map prior).sum :=
    List.sum_le_sum fun p _=>NativeAssignedExpandedTraversals.comparison out eps C cp δ η i p
  refine .inr ⟨k,location,(cheap.trans measured).trans_eq ?_⟩
  unfold NativeAssignedAtomReceipts.price NativeAssignedAtomClassCatalogue.fare NativePreplacementClocks.weight
  rw [((NativeAssignedZoneBudget.recorded bank C cp eps k).2.2.1).trans fee]
  ring

end UndirectedSSSP.NativeAssignedAtomPacketRates
