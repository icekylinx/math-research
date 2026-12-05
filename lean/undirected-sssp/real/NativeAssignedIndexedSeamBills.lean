import NativeAssignedIndexedExteriorDebits
import NativeAssignedWeightedSeams

/-! Expose the site occurrences of exactly the numerical debits of the
mounted mixed forest. Forgetting sites gives the whole existing debit
input in order. Crossing inverse-unit loads are computed on these
same occurrences. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedIndexedSeamBills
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

abbrev Row (i : Fin f.roots.size) := ℝ×(Site (treeAt i.val)×H)×(Site (treeAt i.val)×H)
local notation "R" => Row out eps C cp δ η

def localRows (i : Fin f.roots.size) : List (R i) := edges (treeAt i.val) (dated (page i))
def journal := (pool).flatMap fun i=>(localRows out eps C cp δ η i).map (Sigma.mk i)

def bare (v : Sigma R) : ℝ×H×H := (v.2.1,v.2.2.1.2,v.2.2.2.2)

theorem forgotten :
    ((journal out eps C cp δ η).map (bare out eps C cp δ η))=
      NativeAssignedIndexedExteriorDebits.events out eps C cp δ η := by
  unfold journal NativeAssignedIndexedExteriorDebits.events
  rw [List.map_flatMap]
  apply congrArg (fun g=>(pool).flatMap g)
  funext i
  simp only [List.map_map,Function.comp_def,bare,localRows]
  have eq (x : Site (treeAt i.val)) : ((dated (page i) x).map Prod.snd)=page i x := by
    cases h : page i x <;> simp [dated,h]
  simpa only [eq] using NativeAssignedAnchorShortcuts.map_edges (treeAt i.val) (dated (page i)) Prod.snd

theorem actual_bill :
    (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)=
      ((journal out eps C cp δ η).map (fun v=>
        ((NativeAssignedBatchRoads.reference out eps C cp v.2.2.1.2 v.2.2.2.2).amount:ℝ)/v.2.1)).sum := by
  rw [NativeAssignedIndexedExteriorDebits.real_cost,←forgotten]
  simp only [List.map_map,Function.comp_def,bare]

def occurs (i : Fin f.roots.size) (c : Container (treeAt i.val)) :=
  (localRows out eps C cp δ η i).filter (NativeAssignedWeightedSeams.crossing c)

theorem load (i : Fin f.roots.size) (c : Container (treeAt i.val)) (positive : 0<c.height) :
    ((occurs out eps C cp δ η i c).map (fun v=>v.1⁻¹)).sum≤2*c.height⁻¹ := by
  apply NativeAssignedWeightedSeams.paid c _ positive (page i)
  exact NativeBodyExtremes.ordered (NativeAssignedMixedProgram.hierarchy out eps C cp δ η i) ((Y).widths i)

theorem count (i : Fin f.roots.size) (c : Container (treeAt i.val)) :
    (occurs out eps C cp δ η i c).length≤2 := by
  rw [occurs,←List.countP_eq_length_filter]
  exact NativeAssignedPacketSeams.dated_crossings c (page i)

end UndirectedSSSP.NativeAssignedIndexedSeamBills
