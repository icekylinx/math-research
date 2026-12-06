import NativeAssignedMixedProgram
import NativePhysicalAtomBlocks
import NativeAssignedGlobalSheets
import NativeAssignedAnchorRows
import NativeAssignedMixedAnchorSheet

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

/-- The public bid is the reference road for this physical pair. Runtime
installation obtains its amount from the shared forest-wide batch. -/
def winner (a b : Handle q fresh) : Offer G pts := ⟨a,b,NativeAssignedBatchRoads.reference out eps C cp a b⟩

theorem cheaper (a b : Handle q fresh) (r : Offer G oldPts) (issued : r∈candidates out eps (copy a) (copy b))
    (_left : r.src=copy a) (_right : r.dst=copy b) :
    (winner out eps C cp a b).road.amount≤r.road.amount := by
  let pairs := #v[(a,b)]
  change (NativeAssignedBatchRoads.roads out eps C cp pairs 0).amount≤_
  rcases List.mem_append.mp issued with old|rev
  · rcases List.mem_append.mp old with exterior|forward
    · cases selected : NativePhysicalOuterOffers.readQuote out eps (copy a) (copy b) with
      | none => simp [NativePhysicalOuterOffers.reader,selected] at exterior
      | some z =>
        have eq : r=(⟨copy a,copy b,z⟩ : Offer G oldPts) := by simpa [NativePhysicalOuterOffers.reader,selected] using exterior
        subst r
        exact NativeAssignedBatchRoads.outer_bid out eps C cp pairs 0 z selected
    · obtain ⟨src,held,l,rh,amount,onA,onB⟩ :=
        NativeAssignedAtomMinimum.underlying out eps (copy a) (copy b) r forward
      exact (NativeAssignedBatchRoads.atom_bid out eps C cp pairs 0 src onA onB
        (List.mem_append_left _ held) l rh).trans_eq amount
  · obtain ⟨back,selected,rfl⟩ := List.mem_map.mp rev
    obtain ⟨src,held,l,rh,amount,onB,onA⟩ :=
      NativeAssignedAtomMinimum.underlying out eps (copy b) (copy a) back selected
    exact (NativeAssignedBatchRoads.atom_bid out eps C cp pairs 0 (NativeAssignedAtomMinimum.reverse src) onA onB
      (List.mem_append_right _ (List.mem_map_of_mem (f:=NativeAssignedAtomMinimum.reverse) held)) rh l).trans_eq amount

variable (δ : ℝ≥0) (η : ℝ)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q fresh))
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ seed good δ.coe_nonneg large η micro np
local notation "allRoots" => NativeRetimeItineraryIndex.roots Y T

local notation "source" => (NativeAssignedCalibratedJobs.program out eps C cp δ η).source
local notation "baseNew" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "page" => NativeAssignedInertAnchors.expanded q P fresh δ seed good δ.coe_nonneg large η micro np
local notation "positions" => NativeAssignedAnchorRows.pages q P fresh δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "reference" => NativeAssignedBatchRoads.reference out eps C cp

def sparsePairs := (allRoots).toList.flatMap fun row =>
  let xs := row.filterMap id
  xs.zip xs.tail

def mount :=
  let cells := positions
  let pages := cells.map (·.rows)
  NativeAssignedGlobalSheets.mount source pages (fun ps i => NativeAssignedBatchRoads.roads out eps C cp ps i)
    (sparsePairs out eps C cp δ η)

local notation "staged" => mount out eps C cp δ η
local notation "slots" => fun a : Handle q fresh => (NativeRetimeItineraryIndex.book allRoots).get a.index

def routed (i : Fin f.roots.size) := NativeRetimeMixedService.reader ((staged).sheets.get i) slots baseNew

theorem route_at (i : Fin f.roots.size) :
    routed out eps C cp δ η i=NativeRetimeMixedService.reader
      (NativeRetimeMixedService.sheet source (NativeColdLeaves.listed ((Y).trees i.val) (page i)) reference) slots baseNew := by
  have built := NativeAssignedGlobalSheets.mounted source ((positions).map (·.rows))
    (fun ps i => NativeAssignedBatchRoads.roads out eps C cp ps i) (sparsePairs out eps C cp δ η) reference
    (fun ps j => NativeAssignedBatchRoads.agrees out eps C cp ps j) i
  dsimp only at built
  rw [show ((positions).map (·.rows)).get i=((positions).get i).rows from Vector.getElem_map ..] at built
  have row : ((positions).get i).rows=NativeColdLeaves.listed ((Y).trees i.val) (page i) :=
    NativeAssignedAnchorRows.actual q P fresh δ seed good δ.coe_nonneg large η micro np i
  have ready : (staged).sheets.get i=NativeRetimeMixedService.sheet source
      (NativeColdLeaves.listed ((Y).trees i.val) (page i)) reference :=
    built.trans (congrArg (fun xs : List (Option (Handle q fresh)) => NativeRetimeMixedService.sheet source xs reference) row)
  exact congrArg (fun s => NativeRetimeMixedService.reader s slots baseNew) ready

def inventory : List (Offer G pts) :=
  let ready := staged
  let real := allRoots
  let index := NativeRetimeItineraryIndex.book real
  ready.direct ++ (List.finRange f.roots.size).flatMap fun i =>
    let names := (real.get i).filterMap id
    let query := NativeRetimeMixedService.reader (ready.sheets.get i) (fun a : Handle q fresh => index.get a.index) baseNew
    (names.zip names.tail).map fun p => ⟨p.1,p.2,query p.1 p.2⟩

theorem issued (i : Fin f.roots.size) (a b : Handle q fresh)
    (present : let xs := ((allRoots).get i).filterMap id; (a,b)∈xs.zip xs.tail) :
    winner out eps C cp a b∈inventory out eps C cp δ η := by
  apply List.mem_append_left
  apply NativeAssignedGlobalSheets.bought source ((positions).map (·.rows))
    (fun ps i => NativeAssignedBatchRoads.roads out eps C cp ps i) _ reference
    (fun ps j => NativeAssignedBatchRoads.agrees out eps C cp ps j) a b
  apply List.mem_flatMap.mpr
  refine ⟨(allRoots).get i,?_,present⟩
  exact List.mem_iff_getElem.mpr ⟨i.val,by rw [Vector.length_toList];exact i.isLt,rfl⟩

theorem expanded_offer (i : Fin f.roots.size) (a b : Handle q fresh)
    (present : let xs := ((allRoots).get i).filterMap id; (a,b)∈xs.zip xs.tail) :
    (⟨a,b,routed out eps C cp δ η i a b⟩ : Offer G pts)∈inventory out eps C cp δ η := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_finRange _,List.mem_map_of_mem (f:=fun z : Handle q fresh×Handle q fresh =>
    (⟨z.1,z.2,routed out eps C cp δ η i z.1 z.2⟩ : Offer G pts)) present⟩

/-- Actual sparse and restored-anchor transition counts, including every
carried position and every parallel request. No group is queried twice
merely because several roots request its integer pair. -/
theorem requests :
    (NativeAssignedGlobalSheets.full source ((positions).map (·.rows)) (sparsePairs out eps C cp δ η)).toArray.size=
      (sparsePairs out eps C cp δ η).length+(((positions).map (·.rows)).toList.map List.length).sum := by
  rw [Vector.size_toArray,NativeAssignedGlobalSheets.population]

private theorem lengths {A : Type*} {u : Nat} (v : Vector A u) (measure : A→Nat) :
    v.toList.map measure=(List.finRange u).map (fun i => measure (v.get i)) := by
  apply List.ext_getElem <;> simp [Vector.get]

theorem requests_le :
    (NativeAssignedGlobalSheets.full source ((positions).map (·.rows)) (sparsePairs out eps C cp δ η)).toArray.size≤
      2*((List.finRange f.roots.size).map (fun i => OrderedCuts.rank.lpack ((Y).trees i.val))).sum := by
  let physical := (List.finRange f.roots.size).map (fun i => OrderedCuts.rank.lpack ((Y).trees i.val))
  have regular : ((allRoots).toList.map List.length)=physical := by
    rw [lengths]
    apply List.map_congr_left
    intro i _
    rw [NativeRetimeItineraryIndex.atRoot,NativeColdLeaves.size]
  have filled : (((positions).map (·.rows)).toList.map List.length)=physical := by
    rw [lengths]
    apply List.map_congr_left
    intro i _
    rw [show ((positions).map (·.rows)).get i=((positions).get i).rows from Vector.getElem_map ..,
      NativeAssignedAnchorRows.actual,NativeColdLeaves.size]
  have pairs (rs : List (List (Option (Handle q fresh)))) :
      (rs.flatMap (fun row => let xs := row.filterMap id;xs.zip xs.tail)).length≤(rs.map List.length).sum := by
    induction rs with
    | nil => exact le_rfl
    | cons v vs ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_zip]
      exact Nat.add_le_add ((Nat.min_le_left ..).trans (List.length_filterMap_le ..)) ih
  have prior : (sparsePairs out eps C cp δ η).length≤physical.sum := (pairs _).trans_eq (congrArg List.sum regular)
  rw [requests,filled]
  change (sparsePairs out eps C cp δ η).length+physical.sum≤2*physical.sum
  omega

def compile (i : Fin f.roots.size) := NativeAssignedMixedProgram.compile out eps C cp δ η (inventory out eps C cp δ η) i

theorem normal (i : Fin f.roots.size) :
    NativeCappedGridResidency.Normal (compile out eps C cp δ η i).depth (compile out eps C cp δ η i).program none :=
  NativeAssignedMixedProgram.normal out eps C cp δ η _ i

end UndirectedSSSP.NativeAssignedPhysicalOffers
