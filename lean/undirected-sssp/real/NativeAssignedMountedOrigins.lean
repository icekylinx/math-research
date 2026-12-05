import NativeAssignedMountedRows
import NativeMountedMemorySlotBounds
import NativeMemoryCertificateLocal
import NativeGraftOuterSupport

/-! Recover original certificate vertices and order directly from the mounted
copy calendar used by both assigned placements. Every enabled lane belongs
to its registered buffered component before either relocation. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeAssignedMountedOrigins
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest Root)
open NativeMemoryGraft (Fees)
open NativeMemoryCopies (drop)
open NativeOldRegistration (base)
open NativeWideDefining (Vertex role)
open NativeGraftInnerSources (Shape old)
open NativeCertificateRestrictions (Node)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "H" => NativeMemoryJobs.Handle q D
local notation "live" => NativeMemoryJobs.enabled q P D
local notation "input" => NativeMemoryJobs.roster q P D
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "pt" => NativeCappedMemory.anchors q P D

def location (a : H) := NativeMarkedFiberJobs.location (D).count (D).names (D).fallback (drop a)
def port (a : H) := NativeMountedMemorySlotBounds.label fees f eps (location fees f eps a)
def origin (a : H) := NativeShadowGroups.embed q (((port fees f eps a).map Prod.fst).getD
  (NativeMemoryCertificateOrigins.defaultVertex (q:=q)))
local notation "src" => origin fees f eps
local notation "key" => fun a : H => old q (src a)

theorem found (a : H) (on : live a=true) :
    ∃v : Vertex q × Fin 4,port fees f eps a=some v ∧ base (role q v.1)=base a.role := by
  have first := (Bool.and_eq_true_iff.mp on).1
  have mark := (NativeMarkedFiberJobs.actual_mark (D).names (D).count (D).fallback (drop a) first).2
  change (((port fees f eps a).map (fun v => role q v.1)).map base)=some (base a.role) at mark
  obtain ⟨_,named,rfl_⟩ := Option.map_eq_some_iff.mp mark
  obtain ⟨v,saved,rfl⟩ := Option.map_eq_some_iff.mp named
  exact ⟨v,saved,rfl_⟩

theorem copied (a : H) (on : live a=true) :
    NativeMemoryJobs.copySource q D a=(src a).castSucc := by
  obtain ⟨v,saved,_⟩ := found fees f eps a on
  rw [NativeMemoryJobs.copySource_eq]
  change NativeMountedCopyMemory.sourceId (port fees f eps a)=(src a).castSucc
  simp only [NativeMountedCopyMemory.sourceId,origin,saved,Option.map_some,Option.getD_some]

theorem decoded (a : H) (on : live a=true) :
    NativeGraftPhysicalRouter.source q D a=some (key a) := by
  unfold NativeGraftPhysicalRouter.source NativeMemoryCertificateRouter.source
  rw [copied fees f eps a on]
  simp only [Fin.val_castSucc,dite_eq_left (src a).isLt,Option.map_some]

theorem fits (a : H) (on : live a=true) :
    NativeCertificateRouter.Fits (source:=NativeGraftCombinedNames.points q) (points:=pt) a (key a) := by
  obtain ⟨v,stored,tag⟩ := found fees f eps a on
  have sourceSite := congrArg (fun z : NativeRoles.Address q.addresses.size => z.site) tag
  have site : (role q v.1).site=a.site := sourceSite
  have phase : NativePlanningMetric.sigma q (role q v.1)=NativePlanningMetric.sigma q a.role := by
    rw [←NativeMemoryCertificateOrigins.base_phase (q:=q) (role q v.1),tag,NativeMemoryCertificateOrigins.base_phase]
  let native := NativePlanningLegs.at_target q v.1
  let physical := NativeCappedMemory.projection q D a
  have same : src a=NativeShadowGroups.embed q v.1 := by simp [origin,stored]
  change NativeCertificateRouter.Fits (source:=NativeGraftCombinedNames.points q) (points:=pt) a (old q (src a))
  rw [same]
  have moved := NativeGraftCombinedPockets.origin (NativeShadowGroups.embed q v.1)
  refine ⟨moved.1.trans ?_,moved.2.trans ?_⟩
  · rw [native.1,physical.1]
    exact congrArg (fun x => ((NativeRoles.table (NativeGroupedSolve.geometry q P)).get x).host) site
  · rw [native.2,physical.2,phase]

theorem physical : NativeMemoryJobs.physicalRoster q P D=NativeCertificateCachedBills.shared (state) (key) (input) := by
  change NativeCertificateCopies.roster (NativeMemoryJobs.copySource q D) (input) (NativeGraftSourceSchedule.order bank)=_
  rw [NativeGraftCombinedSchedule.actual bank eps]
  exact (NativeMemoryCertificateOrder.extend (src) (NativeMemoryJobs.copySource q D) (input)
    (NativeGraftSourceSchedule.oldOrder bank)
    (fun a h => copied fees f eps a ((NativeMemoryJobs.roster_exact q P D a).mp h).2)).trans
    (NativeGraftCombinedSchedule.copies bank (src) (input))

theorem ordered : (NativeMemoryJobs.physicalRoster q P D).filter (fun a => a.role.role.real)=
    NativeCertificateCachedBills.shared (state) (key) ((input).filter (fun a => a.role.role.real)) := by
  rw [physical]
  exact (NativeCertificateCopyRoster.select _ _ _ _).symm

private theorem rawName (r : Root bank) (v : Vertex q × Fin 4)
    (saved : v∈(NativeOrdinaryGraftedService.emit r).map Prod.fst) : NativeShadowGroups.embed q v.1∈r.raw.leaves := by
  obtain ⟨z,listed,in_⟩ := List.mem_flatMap.mp ((NativeMountedCopyUniqueness.emits r).mem_iff.mp saved)
  obtain ⟨x,member,digits⟩ := List.mem_flatMap.mp in_
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp digits
  rw [←NativeForestVolume.cut_names (fun h => decide (h<1)) r.raw,←r.pockets]
  exact List.mem_flatMap.mpr ⟨z.raw,List.mem_map_of_mem listed,(NativeGraftedNames.label z x).mp member⟩

theorem buffered (i : Fin f.roots.size) (a : H) (on : live a=true) (home : (location fees f eps a).tree=i.val) :
    src a∈f.roots[i].raw.leaves := by
  obtain ⟨v,stored,_⟩ := found fees f eps a on
  have fromRoot (z : OrderedCuts.Location (D).trees) (h : z.tree=i.val)
      (read : NativeMountedMemorySlotBounds.label fees f eps z=some v) :
      v∈(NativeOrdinaryGraftedService.emit f.roots[i]).map Prod.fst := by
    rcases z with ⟨j,x⟩
    change j=i.val at h
    subst j
    exact (NativeMountedMemorySlotBounds.local_law fees f eps i v).1 x read
  have named := rawName f.roots[i] v (fromRoot _ home stored)
  simpa only [origin,stored,Option.map_some,Option.getD_some] using named

private def roof : NativeAtomPockets.Pocket q→Nat
  | .leaf _ => 1
  | .join _ e _ => e.height+1

theorem component (i : Fin f.roots.size) :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧ ∃u : Node t,
      (∀x,x∈f.roots[i].raw.leaves ↔ old q x∈u.tree.leaves) ∧
      ∀a : H, live a=true → (location fees f eps a).tree=i.val → key a∈u.tree.leaves := by
  let z := f.roots[i].raw
  have own (t : NativeAtomPockets.Pocket q) : t∈t.cutSubtrees (fun h => decide (h<roof (q:=q) t)) := by
    cases t <;> simp [NativeMergeHierarchy.Tree.cutSubtrees,roof]
  have positive (t : NativeAtomPockets.Pocket q) : 0<roof (q:=q) t := by cases t <;> simp [roof]
  obtain ⟨r,t,held,u,law⟩ := NativeGraftOuterSupport.cover bank eps _ (positive z) z
    (List.mem_flatMap.mpr ⟨z,f.member i,own z⟩)
  exact ⟨r,t,held,u,law,fun a on home => (law _).mp (buffered fees f eps i a on home)⟩

end UndirectedSSSP.NativeAssignedMountedOrigins
