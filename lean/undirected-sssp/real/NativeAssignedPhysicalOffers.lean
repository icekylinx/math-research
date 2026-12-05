import NativeAssignedMixedProgram
import NativePhysicalAtomBlocks

/-! Install the minimum of exterior and both oriented atom fares on
each consecutive pair of the calibrated assigned/promoted itinerary. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedPhysicalOffers
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Offer adjacent buckets)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "oldPts" => NativeCappedMemory.anchors q P D
local notation "pts" => NativeCappedMemory.anchors q P fresh
local notation "base" => NativeMemoryPhysicalRoutes.quotes q P D
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "table" => NativePhysicalAtomOffers.directory eps bank

def reverse {A V J : Type*} {g : OriginalOutput.Graph V ℝ≥0 J} {p : NativeClockGaps.Anchors A V}
    (r : Offer g p) : Offer g p := ⟨r.dst,r.src,⟨r.road.amount,⟨r.road.leg.back,r.road.priced⟩⟩⟩

noncomputable def candidates : Handle q D → Handle q D → List (Offer G oldPts) :=
  let outer := NativePhysicalOuterOffers.reader out eps
  let atom := NativePhysicalAtomOffers.pair out eps table
  fun x y => (outer (x,y)).toList ++ atom x y ++ (atom y x).map reverse

noncomputable def winner : Handle q fresh → Handle q fresh → Offer G pts := by
  let gather := candidates out eps
  intro a b
  let old := (gather (copy a) (copy b)).foldl (NativeRetimeMixedService.compare (copy a) (copy b))
    (base (copy a) (copy b))
  refine ⟨a,b,old.amount,?_⟩
  obtain ⟨l,h⟩ := old.realized
  exact ⟨⟨l.horizontal,l.path,l.vertical,l.shift⟩,h⟩

theorem cheaper (a b : Handle q fresh) (r : Offer G oldPts) (issued : r∈candidates out eps (copy a) (copy b))
    (left : r.src=copy a) (right : r.dst=copy b) :
    (winner out eps C cp a b).road.amount≤r.road.amount := by
  let X := candidates out eps (copy a) (copy b)
  change (X.foldl (NativeRetimeMixedService.compare (copy a) (copy b)) (base (copy a) (copy b))).amount≤_
  rw [←left,←right]
  exact NativeRetimeMixedService.fold_purchased X r issued _

variable (δ : ℝ≥0) (η : ℝ)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q fresh))
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ seed good δ.coe_nonneg large η micro np
local notation "allRoots" => NativeRetimeItineraryIndex.roots Y T

noncomputable def inventory : List (Offer G pts) :=
  let choose := winner out eps C cp
  (allRoots).toList.flatMap fun row =>
    let xs := row.filterMap id
    (xs.zip xs.tail).map (fun p => choose p.1 p.2)

theorem issued (i : Fin f.roots.size) (a b : Handle q fresh)
    (present : let xs := ((allRoots).get i).filterMap id; (a,b)∈xs.zip xs.tail) :
    winner out eps C cp a b∈inventory out eps C cp δ η := by
  apply List.mem_flatMap.mpr
  refine ⟨(allRoots).get i,?_,List.mem_map_of_mem (f:=fun z => winner out eps C cp z.1 z.2) present⟩
  exact List.mem_iff_getElem.mpr ⟨i.val,by rw [Vector.length_toList];exact i.isLt,rfl⟩

def compile (i : Fin f.roots.size) := NativeAssignedMixedProgram.compile out eps C cp δ η (inventory out eps C cp δ η) i

theorem normal (i : Fin f.roots.size) :
    NativeCappedGridResidency.Normal (compile out eps C cp δ η i).depth (compile out eps C cp δ η i).program none :=
  NativeAssignedMixedProgram.normal out eps C cp δ η _ i

end UndirectedSSSP.NativeAssignedPhysicalOffers
