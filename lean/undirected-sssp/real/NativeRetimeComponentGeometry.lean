import NativeGraftOuterSupport
import NativeGraftCopyPockets
import NativeRetimeMemoryService
import NativeMemoryPacketBills

/-! Every named endpoint of a registered job comes from its own buffered
root.  The combined certificate therefore supplies all physical quotes
used by that job, even after both placement passes. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeRetimeComponentGeometry
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees Piece optTree optSource)
open NativeShadowGroups (embed)
open NativeCertificateRestrictions (Node)
open NativeGraftInnerSources (Shape old)
open NativeReserveMetricBounds (names)
open NativeMemoryJobs (Handle capacity)
open MarkTree (Site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
section Components
variable {prep : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {b : NativeAtomBank.Bank q limit prep idx ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => Handle q (out.forest eps)
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "atOld" => NativeMemoryCertificateOrigins.location out eps
local notation "state" => NativeGraftCombinedRoster.state b

private theorem member_root (z : Piece fees b) (x : Site z.tree) (v : NativeWideDefining.Vertex q)
    (got : z.source x=some v) : embed q v∈z.book.root.raw.leaves := by
  have inside := NativeGraftCopyPockets.mem z x v got
  have pocket : NativeGraftCopyPockets.pocket z x∈z.book.root.raw.cutSubtrees (fun h => decide (h<1)) := by
    rw [←z.book.root.pockets]
    exact List.mem_map_of_mem (NativeZeroGraft.present z.book.root.shell (NativeGraftCopyPockets.owner z x))
  rw [←NativeForestVolume.cut_names (fun h => decide (h<1)) z.book.root.raw]
  exact List.mem_flatMap.mpr ⟨_,pocket,inside⟩

theorem buffered (i : Fin f.roots.size) (a : H)
    (live : NativeMemoryJobs.enabled q P D a=true) (home : (atOld a).tree=i.val) :
    origin a∈f.roots[i].raw.leaves := by
  let loc := atOld a
  obtain ⟨v,got,_⟩ := NativeMemoryCertificateOrigins.found out eps a live
  have stored : out.roots[loc.tree]?=some (NativeMemoryGraft.install fees (NativeGraftedNames.book f.roots[i])) := by
    rw [show loc.tree=i.val from home,out.get i]
  have extract (slot : Option (Piece fees b)) (x : Site (optTree slot))
      (z : Piece fees b) (read : slot=some z) (named : optSource slot x=some v) :
      embed q v∈z.book.root.raw.leaves := by
    subst slot
    exact member_root z x v named
  simpa only [NativeMemoryCertificateOrigins.origin,got,Option.getD_some,NativeMemoryGraft.install,NativeGraftedNames.book] using
    extract _ loc.site _ stored got

private def roof : NativeAtomPockets.Pocket q→Nat
  | .leaf _ => 1
  | .join _ e _ => e.height+1

theorem component (i : Fin f.roots.size) :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧
      ∀a : H,NativeMemoryJobs.enabled q P D a=true → (atOld a).tree=i.val → old q (origin a)∈t.leaves := by
  let z := f.roots[i].raw
  have own (t : NativeAtomPockets.Pocket q) : t∈t.cutSubtrees (fun h => decide (h<roof (q:=q) t)) := by
    cases t <;> simp [Tree.cutSubtrees,roof]
  have positive (t : NativeAtomPockets.Pocket q) : 0<roof (q:=q) t := by cases t <;> simp [roof]
  have kept : z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) (roof (q:=q) z) :=
    List.mem_flatMap.mpr ⟨z,f.member i,own z⟩
  obtain ⟨r,t,stored,u,law⟩ := NativeGraftOuterSupport.cover b eps (roof (q:=q) z) (positive z) z kept
  exact ⟨r,t,stored,fun a on home => u.subset ((law _).mp (buffered out eps i a on home))⟩

private theorem occurs {A : Type} (t : NativeCappedForest.ClockTree) (name : Site t→Option A) (a : A)
    (member : a∈names t name) : ∃x,name x=some a := by
  induction t with
  | vertex b =>
    refine ⟨.vertex b,?_⟩
    symm
    simpa [names,NativeColdLeaves.listed] using member
  | join l w r il ir =>
    simp only [names,NativeColdLeaves.listed,List.filterMap_append,List.mem_append] at member
    rcases member with left|right
    · obtain ⟨x,h⟩ := il _ left
      exact ⟨.left x,h⟩
    · obtain ⟨x,h⟩ := ir _ right
      exact ⟨.right x,h⟩

end Components

local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
variable {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => Handle q D
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "atOld" => NativeMemoryCertificateOrigins.location out eps
local notation "state" => NativeGraftCombinedRoster.state bank

def packetRows (δ η ν : ℝ) (i tick : Nat) : List H :=
  ((NativeMemoryJobs.physicalRoster q P D).filter (fun a => a.role.role.real)).filter
    (NativeSoftBodyPacketRoster.selected q P D δ η ν i tick)

theorem packet_component (δ η ν : ℝ) (i : Fin f.roots.size) (tick : Nat) :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧ ∀a∈packetRows out eps δ η ν i.val tick,
      old q (origin a)∈t.leaves := by
  obtain ⟨r,t,stored,inside⟩ := component out eps i
  refine ⟨r,t,stored,?_⟩
  intro a mem
  obtain ⟨present,yes⟩ := List.mem_filter.mp mem
  have real := (List.mem_filter.mp present).1
  have live := ((NativeMemoryJobs.roster_exact q P D a).mp
    ((NativeMemoryJobs.physicalRoster_perm q P D).mem_iff.mp real)).2
  exact inside a live (of_decide_eq_true yes).1

theorem packet_group (δ η ν : ℝ) (i tick : Nat) (t : Shape q) (u : Node t)
    (inside : ∀a∈packetRows out eps δ η ν i tick,old q (origin a)∈u.tree.leaves) :
    packetRows out eps δ η ν i tick=NativeMemoryCertificateGroups.group (q:=q)
      (b:=NativeGraftPhysicalRouter.canonical q limit ε) (f:=f) (d:=d) (fees:=fees) out eps t u
      (NativeSoftBodyPacketRoster.selected q P D δ η ν i tick) := by
  unfold packetRows NativeMemoryCertificateGroups.group
  rw [NativeSoftBodyRosterUnique.real_stream]
  conv_rhs => rw [List.filter_filter]
  apply List.filter_congr
  intro a present
  let select := NativeSoftBodyPacketRoster.selected q P D δ η ν i tick
  change select a=(select a && decide (old q (origin a)∈u.tree.leaves))
  cases yes : select a with
  | false => rfl
  | true =>
    have member := inside a (List.mem_filter.mpr ⟨present,yes⟩)
    simp [member]

/-- Every physical packet has an installed path quote in a single
combined component, including packets selected by a sparse body view. -/
theorem packet (δ η ν : ℝ) (i : Fin f.roots.size)
    (pkt : NativeSoftBodyPacketSites.Packet (NativeLaneAnchors.tree ν (NativeMemoryJobs.oldTrees q P D δ i.val))) :
    let chosen := packetRows out eps δ η ν i.val (NativeSoftBodyPacketSites.tick pkt)
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧
      NativeMemoryInstalledRoutes.bill (q:=q) (limit:=limit) (ε:=ε) (f:=f) (d:=d) (fees:=fees) out eps chosen≤
        2*(t.links.map (fun e => (e.id:ℝ))).sum := by
  dsimp only
  obtain ⟨r,t,stored,inside⟩ := packet_component out eps δ η ν i (NativeSoftBodyPacketSites.tick pkt)
  refine ⟨r,t,stored,?_⟩
  rw [packet_group out eps δ η ν _ _ t .root inside]
  exact NativeMemoryInstalledRoutes.budget out eps r t stored .root _

variable (δ η : ℝ) (slot : Fin (capacity q (out.forest eps)))
local notation "L" => NativeMemoryRegistration.raw q P D δ η slot
local notation "X" => NativeMemoryJobs.family q P D δ η (NativeMemoryRegistration.micro q) (NativeMemoryRegistration.micro_positive q)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "quote" => NativeMemoryPhysicalRoutes.prices q P D
local notation "dist" => NativeMemoryCertificateGroups.query out eps
variable (j : NativeCopiedForest.Job q.addresses.size (2*capacity q (out.forest eps)) (out.forest eps).count)
  (listed : j∈(NativeMemoryRegistration.raw q (NativeRadialCompiler.parameters q.addresses.size) (out.forest eps) δ η slot).jobs)

include listed in
theorem agrees : NativeAdjacentPhysicalPlan.Agrees quote dist j.original.tree j.original.location.handle := by
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,live,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
  obtain ⟨r,t,stored,inside⟩ := component out eps i
  have fromRoot (a : H) (member : a∈names ((X).trees i.val) (NativeFiberJobs.handle X T i)) :
      NativeMemoryJobs.enabled q P D a=true ∧ old q (origin a)∈t.leaves := by
    obtain ⟨x,read⟩ := occurs _ _ _ member
    obtain ⟨_,on,_,placed⟩ := (NativeFiberJobs.handle_iff X T i x a).mp read
    exact ⟨on,inside a on (congrArg Prod.fst placed)⟩
  intro a ha c hc
  obtain ⟨onA,atA⟩ := fromRoot a ha
  obtain ⟨onC,atC⟩ := fromRoot c hc
  let fallback := NativeMemoryPhysicalRoutes.fallback q P D
  change (NativeGraftPhysicalRouter.run q P D fallback limit ε a c).amount=_
  rw [NativeGraftPhysicalRouter.installed _ _ _ _ limit ε eps]
  exact NativeGraftPhysicalRouter.select q P D bank eps fallback a c
    (NativeMemoryCertificateLocal.decoded out eps a onA) (NativeMemoryCertificateLocal.decoded out eps c onC)
    (NativeMemoryCertificateLocal.fits out eps a onA) (NativeMemoryCertificateLocal.fits out eps c onC) stored atA atC

theorem normalized :
    let code := NativeRetimeMemoryService.compile q P D δ η slot j listed
    NativeCappedGridResidency.Normal code.depth code.program none :=
  NativeRetimeMemoryService.normalized_at q P D δ η slot j listed dist (NativeMemoryInstalledRoutes.triangle out eps)
    (agrees out eps δ η slot j listed)

end UndirectedSSSP.NativeRetimeComponentGeometry
