import NativeAssignedPivotSubtreePrices

/-! An ordered subsequence of the actual physical roster traverses a
retained source subtree once. Compare every purchased pair separately
against the certificate metric before summing the real source-order walk. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedSourceOrderedWalks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle)
open NativeGraftInnerSources (Shape old)
open NativeCertificateRestrictions (Node)
open NativeReserveMetricBounds (span)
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
local notation "restore" => NativePreplacementRoster.castBack q D clocks fit (fresh).shapes (fresh).positive
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "base" => NativeMemoryPhysicalRoutes.quotes q P D
local notation "state" => NativeGraftCombinedRoster.state (NativeGraftPhysicalRouter.canonical q limit ε)


local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "fare" => fun a b=>(NativeAssignedBatchRoads.reference out eps C cp a b).amount

def rows (keep : Handle q fresh→Bool) :=
  ((NativeMemoryJobs.physicalRoster q P fresh).filter (fun a=>a.role.role.real)).filter keep

theorem listed (keep : Handle q fresh→Bool) (a : Handle q fresh) (kept : a∈rows out eps C cp keep) :
    a∈NativeMemoryJobs.orderedRoster q P fresh ∧ a.role.role.real=true := by
  obtain ⟨both,_⟩ := List.mem_filter.mp kept
  obtain ⟨atA,real⟩ := List.mem_filter.mp both
  exact ⟨(NativeMemoryJobs.orderedRoster_members q P fresh a).mpr
    ((NativeMemoryJobs.physicalRoster_perm q P fresh).mem_iff.mp atA),real⟩

theorem select (keep : Handle q fresh→Bool) (t : Shape q) (u : Node t)
    (covers : ∀a∈rows out eps C cp keep,old q (origin (copy a))∈u.tree.leaves) :
    (rows out eps C cp keep).map copy=NativeMemoryCertificateGroups.group out eps t u (fun a=>keep (restore a)) := by
  let kept := fun a : Handle q D=>keep (restore a)
  have order := NativePreplacementRoster.filtered q P D clocks fit (fresh).shapes (fresh).positive keep
  change (rows out eps C cp keep).map copy=_ at order
  rw [order,NativeMemoryCertificateGroups.group,NativeSoftBodyRosterUnique.real_stream]
  conv_rhs => rw [List.filter_filter]
  apply List.filter_congr
  intro a listed
  change kept a=(kept a && decide (old q (origin a)∈u.tree.leaves))
  cases h : kept a with
  | false => rfl
  | true =>
    have present := order.symm ▸ List.mem_filter.mpr ⟨listed,h⟩
    obtain ⟨z,member,eq⟩ := List.mem_map.mp present
    have yes := eq ▸ covers z member
    simp [yes]

private theorem mapSpan {A B : Type} (image : A→B) (paid : A→A→ℝ≥0) (charge : B→B→ℝ)
    (bounds : ∀a b,(paid a b:ℝ)≤charge (image a) (image b)) (xs : List A) :
    (span paid xs:ℝ)≤(((xs.map image).zip (xs.map image).tail).map (fun p => charge p.1 p.2)).sum := by
  rw [NativeReserveMetricBounds.zipped,NNReal.coe_list_sum,←List.map_tail,List.zip_map]
  simp only [List.map_map,Function.comp_def]
  exact List.sum_le_sum (fun z _ => bounds z.1 z.2)

theorem total (xs : List (Handle q fresh)) :
    (span fare xs:ℝ)≤NativeMemoryInstalledRoutes.bill out eps (xs.map copy) := by
  apply mapSpan (copy) (fare) (fun a b => (NativeMemoryPhysicalRoutes.roads q P D a b).cost) _ xs
  intro a b
  rw [NativeMemoryPhysicalRoutes.priced]
  exact_mod_cast (NativeAssignedPivotSubtreePrices.baseline out eps C cp a b).trans
    (NativeAssignedPromotedSourceBills.quote_le out eps C cp a b)

theorem subtree (keep : Handle q fresh→Bool) (r : Fin (NativeGraftCombinedNames.Count q)) (t : Shape q)
    (record : (state).trees.get r=some t) (u : Node t)
    (covers : ∀a∈rows out eps C cp keep,old q (origin (copy a))∈u.tree.leaves) :
    (span fare (rows out eps C cp keep):ℝ)≤2*NativePreplacementClocks.weight u.tree := by
  have actual := total out eps C cp (rows out eps C cp keep)
  rw [select out eps C cp keep t u covers] at actual
  exact actual.trans (NativeMemoryInstalledRoutes.budget out eps r t record u _)

end UndirectedSSSP.NativeAssignedSourceOrderedWalks
