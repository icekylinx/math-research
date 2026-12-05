import NativeAssignedMountedSeamUnits

/-! Identify the occupied ordinary source bin and its stored graph endpoint for each
real expanded occurrence. Aliases within one bin pay zero in the actual
same-site auction, including aliases with different source names. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeAssignedMountedCopyEndpoints
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryGraft (Fees)
open NativeGraftedClocks (Forest)
open NativeGraftInnerSources (old)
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
local notation "Y" => (NativeAssignedMountedService.configuration fees f eps η).family
local notation "page" => NativeAssignedInertAnchors.expanded q P D ε 0 good ε.coe_nonneg guard η micro mp
local notation "key" => fun a : H => old q (NativeAssignedMountedOrigins.origin fees f eps a)

local notation "atOld" => NativeAssignedMountedOrigins.location fees f eps

open OrderedCuts (rank)
open MarkTree (Site)
open NativeWideDefining (Vertex role)
open NativeOrdinaryGraftedMetric (points)
local notation "rt" => fun i : Fin f.roots.size => f.roots[i]
local notation "tape" => NativeMountedExteriorInstall.install f eps
local notation "payment" => fun i : Fin f.roots.size => NativeMountedCopyCalendar.payment fees f eps (rt i) (f.member i)
local notation "current" => NativeCappedMemory.anchors q P D
local notation "live" => NativeMemoryJobs.enabled q P D
local notation "slot" => NativeAssignedMountedSeamUnits.slot fees f eps
local notation "back" => NativeAssignedMountedSeamUnits.beforeAt fees f eps
local notation "roots" => NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps)
local notation "edge" => NativeAdjacentBoundaries.edges
local notation "cross" => NativeAssignedMountedBridgeSources.crossing fees f eps η

def ordinary (i : Fin f.roots.size) (a : H) : Site (NativeOrdinaryGraftedService.mounted (rt i)) :=
  NativeMountedCopyFibers.outer fees (tape (rt i)) (back i (slot i a))

def vertex (i : Fin f.roots.size) (x : Site (NativeOrdinaryGraftedService.mounted (rt i))) : Vertex q :=
  (tape (rt i)).sheet.labels.get (NativeMountedTapeCoordinates.coordinate f eps (rt i) ⟨rank x,OrderedCuts.rank_lt x⟩)

private theorem mark {one two : NativeMountedCopyMemory.Piece q} (eq : one=two) (x : Site one.tree) :
    two.mark (rank ((congrArg NativeMountedCopyMemory.Piece.tree eq) ▸ x))=one.mark (rank x) := by
  cases eq
  rfl

theorem named (i : Fin f.roots.size) (a : H) (home : (atOld a).tree=i.val) :
    NativeMountedCopyFibers.named fees (tape (rt i)) (back i (slot i a))=NativeAssignedMountedOrigins.port fees f eps a := by
  let x := slot i a
  have loc : atOld a=(⟨i.val,x⟩ : OrderedCuts.Location (D).trees) :=
    NativeMarkedFiberJobs.key_inj (D).trees (NativeAssignedMountedSeamUnits.homeSlot fees f eps i a home)
  have saved : (roots i.val).mark (rank x)=NativeAssignedMountedOrigins.port fees f eps a :=
    (congrArg (NativeMountedMemorySlotBounds.label fees f eps) loc).symm
  let y := (NativeAssignedMountedSeamUnits.root fees f eps i) ▸ x
  have eq : NativeRetimePayment.forward (payment i) (back i x)=y := NativeRetimePayment.onto (payment i) y
  have num := NativeMountedCopyMemory.placed fees f eps (rt i) (f.member i) (back i x)
  unfold NativeMountedCopyCalendar.normalize at num
  rw [eq] at num
  exact num.symm.trans ((mark (NativeMountedCopyMemory.root fees f eps i) x).trans saved)

theorem aligned (i : Fin f.roots.size) (a : H) (on : live a=true) (home : (atOld a).tree=i.val) :
    (current).site a=(points q).site (vertex f eps i (ordinary fees f eps i a)) ∧
      (current).offset a=(points q).offset (vertex f eps i (ordinary fees f eps i a)) := by
  obtain ⟨v,saved,tag⟩ := NativeAssignedMountedOrigins.found fees f eps a on
  have src := NativeMountedCopyCalendar.aligned fees f eps (rt i) (f.member i) (back i (slot i a)) v.1 v.2
    ((named fees f eps i a home).trans saved)
  have sourceSite := congrArg (fun z : NativeRoles.Address q.addresses.size => z.site) tag
  have site : (role q v.1).site=a.site := sourceSite
  have phase : NativePlanningMetric.sigma q (role q v.1)=NativePlanningMetric.sigma q a.role := by
    rw [←NativeMemoryCertificateOrigins.base_phase (q:=q) (role q v.1),tag,NativeMemoryCertificateOrigins.base_phase]
  have loc := NativeCappedMemory.projection q D a
  refine ⟨loc.1.trans ((congrArg (fun z => ((NativeRoles.table (NativeGroupedSolve.geometry q P)).get z).host) site.symm).trans src.1),
    loc.2.trans (phase.symm.trans src.2)⟩

theorem distinct (i : Fin f.roots.size) (e) (hit : e∈cross i) :
    ordinary fees f eps i e.2.1≠ordinary fees f eps i e.2.2 := by
  have saved := List.mem_filter.mp hit
  have different : key e.2.1≠key e.2.2 ∧ ((current).site e.2.1≠(current).site e.2.2 ∨
      (current).offset e.2.1≠(current).offset e.2.2) := of_decide_eq_true saved.2
  obtain ⟨x,y,one,two,_⟩ := NativeAssignedAnchorShortcuts.edge_sites _ _ e saved.1
  obtain ⟨onA,homeA⟩ := NativeAssignedMountedBridgeSources.home fees f eps η i x _ one
  obtain ⟨onB,homeB⟩ := NativeAssignedMountedBridgeSources.home fees f eps η i y _ two
  have a := aligned fees f eps i _ onA homeA
  have b := aligned fees f eps i _ onB homeB
  intro same
  rw [same] at a
  exact different.2.elim (fun h => h (a.1.trans b.1.symm)) (fun h => h (a.2.trans b.2.symm))

end UndirectedSSSP.NativeAssignedMountedCopyEndpoints
