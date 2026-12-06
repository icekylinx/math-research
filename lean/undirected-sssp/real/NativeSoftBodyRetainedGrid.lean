import NativeSoftBodyBracketHeader
import NativeRetainedQuotedAgenda
import NativeMixedForestBudget

/-! The mixed-itinerary solver's retained root samples determine the
permanent grid of every bracketed hanging child. Its static spacing
and reserve alternatives are derived from its actual scale assignment. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2400000
namespace UndirectedSSSP.NativeSoftBodyRetainedGrid
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeQuotedForestEntries (Entry)
open NativeSoftBodyWarmChronology (readings)
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyObservedGrid (Seen)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
variable (offers : List (NativeRetimeMixedService.Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q p D)))
local notation "route" => NativeMixedForestBudget.routing q p D δ ε slot offers
variable (e : Entry q p D δ ε slot (NativeMixedForestBudget.routing q p D δ ε slot offers))
local notation "quotes" => (route) e.job e.listed
local notation "slots" => NativeColdMount.slots q p D δ ε slot e.job e.listed
local notation "code" => NativeQuotedMemoryService.compile q p D δ ε slot (quotes) e.job e.listed
local notation "tree" => NativeQuotedMemoryService.tree q p D δ ε slot (quotes) e.job e.listed
local notation "loc" => NativeQuotedMemoryService.location q p D δ ε slot (quotes) e.job e.listed
local notation "family" => NativeSoftBodyBusiness.atSite (loc) (NativeCopiedReceipts.compiled (L))
  (NativeSoftBodyMemory.bank q p D δ ε slot) (NativeSoftBodyMemory.owner (NativeRoles.table (geometry q p)))
local notation "task" => NativeQuotedRootCalendar.job q p D δ ε slot (quotes) e.job e.listed

def physical := (NativeSoftBodySlotPreparation.atJob q p D δ ε slot (quotes) e.job e.listed (slots).names rfl).val

theorem regular : NativeSoftBodySpacedTree.Normal (code).depth (code).program none := by
  let machine := physical q p D δ ε slot offers e
  have eq : machine.code=(code) := (NativeSoftBodySlotPreparation.atJob q p D δ ε slot (quotes) e.job e.listed (slots).names rfl).property
  have fit := machine.consistent
  rw [eq] at fit
  let dist := NativeRetimeMixedService.metric q p D δ ε slot offers e.job
  have triangle : ∀a b c,dist a c≤dist a b+dist b c := NativeRetimeMixedService.triangle _ _
  have normal := NativeQuotedMemoryService.normalized_at q p D δ ε slot (quotes) e.job e.listed dist triangle
    (NativeRetimeMixedService.agrees q p D δ ε slot offers e.job e.listed)
  let prices := fun a b => ((quotes) a b).amount
  let t := e.job.original.tree
  let pos := NativeClockMemory.positive q p D δ ε slot e.job e.listed
  have ordered := NativeAdjacentPhysicalPlan.ordered prices t pos (NativeQuotedMemoryService.hierarchy q p D δ ε slot e.job e.listed)
    e.job.original.location.handle
  have spaced : NativeSoftBodySpacedTree.Spaced none (tree) :=
    NativeSoftBodySpacedTree.assigned _ none (NativeScaleMass.safe 2 (by decide) _ ordered)
  exact NativeSoftBodySpacedTree.compiled machine.table _ _ fit spaced normal

theorem samples :
    let machine := physical q p D δ ε slot offers e
    ∃lookup : Nat → Option Row,∀x∈readings e,
      Seen lookup none 0 machine.view ((task).opening e.before) ((task).cap e.before) x.reading := by
  let machine := physical q p D δ ε slot offers e
  have eq : machine.code=(code) := (NativeSoftBodySlotPreparation.atJob q p D δ ε slot (quotes) e.job e.listed (slots).names rfl).property
  have fit := machine.consistent
  rw [eq] at fit
  let start := NativeColdPhysical.mount (slots) ((task).initial e.before)
  have all := NativeSoftBodyGridTraversal.samples (slots) (code).leaders (loc) (family) machine.table (code).depth (code).program fit
    (regular q p D δ ε slot offers e) ((task).opening e.before) ((task).cap e.before) start rfl
  let fit_ := NativeQuotedMemoryService.payment q p D δ ε slot (quotes) e.job e.listed
  let out := (NativeQuotedMemoryService.execute q p D δ ε slot (quotes) e.job e.listed e.before).1
  have same : readings e=out.samples := by
    unfold readings Entry.samples
    rw [e.executed]
    change (out.samples.map (NativeRetimeProjection.sample fit_)).map (NativeSoftBodyWarmChronology.normalized fit_)=out.samples
    simp [List.map_map,Function.comp_def,NativeSoftBodyWarmChronology.undo]
  rw [same];exact all

theorem retained (compare : DecidableLE ℝ)
    (entry : {e // e∈(NativeRetainedQuotedAgenda.run q p D δ ε slot (route) compare).opened}) :
    let e := entry.val
    let physical := physical q p D δ ε slot offers e
    ∃lookup : Nat → Option Row,∀(v : NativeVirtualTree.View (NativeQuotedMemoryService.tree q p D δ ε slot ((route) e.job e.listed) e.job e.listed))
      (spine : NativeWarmPaths.Spine v.tree) (early middle late : NativePhysicalCalendar.Sample H H _) (a b c : Site v.tree)
      (i : Fin spine.width),[late,middle,early].Sublist (readings e) → v.site a=early.reading.address →
      v.site b=middle.reading.address → v.site c=late.reading.address → spine.position b≤i.val →
      i.val<spine.position a → i.val<spine.position c →
      let target := NativeSoftBodyGroupGrid.branch v spine i
      let id := NativeSoftBodyGroupOwner.owner physical.view target 0
      let dir := NativeCappedFrameOwners.build physical.view (NativeCutPatches.index _)
      let cut := NativeSoftBodyWarmChronology.cut v spine b middle.reading
      dir[(NativeGroupLookup.box target (NativeCutPatches.index _) 0).middle]?=some id ∧
        ∃m,lookup id=some (NativeWarmHook.pitch target,m) ∧ cut=NativeSchedule.lowerCut cut.endpoint ∧
          NativeAlignment.OnGrid m.origin (NativeWarmHook.pitch target) cut.endpoint ∧ early.reading.event.key<cut.endpoint ∧ cut.endpoint≤late.reading.event.key := by
  let machine := physical q p D δ ε slot offers entry.val
  obtain ⟨lookup,present⟩ := samples q p D δ ε slot offers entry.val
  obtain ⟨rd,reserve,valid⟩ := machine.numbered
  refine ⟨lookup,?_⟩
  intro v spine early middle late a b c i order first here last shallow prior future
  exact NativeSoftBodyGroupGrid.deep machine.view valid lookup v spine (NativeSoftBodyWarmChronology.recorded entry.val) present
    early middle late order a b c first here last i shallow prior future

/-- The last physical page and the returned samples describe the same
packet grid. A cached header read at the signed owner of a bracket gives
the origin of the observed ordinary cut. -/
theorem archived (compare : DecidableLE ℝ) :
    let out := NativeRetainedQuotedAgenda.run q p D δ ε slot (route) compare
    let archive := out.carry.warm
    (out.opened=[] ∧ archive.last=NativeSoftBodyWarmArchive.empty.last) ∨
      ∃e,out.opened.getLast?=some e ∧
        let chosenQuotes := (route) e.job e.listed
        let rootTree := NativeQuotedMemoryService.tree q p D δ ε slot chosenQuotes e.job e.listed
        ∃physical : NativeColdGeometry.View H none rootTree,
          ∀(v : NativeVirtualTree.View rootTree) (spine : NativeWarmPaths.Spine v.tree) (early middle late : NativePhysicalCalendar.Sample H H _) (a b c : Site v.tree) (i : Fin spine.width),
            [late,middle,early].Sublist (readings e) →
            v.site a=early.reading.address → v.site b=middle.reading.address → v.site c=late.reading.address →
            spine.position b≤i.val → i.val<spine.position a → i.val<spine.position c →
            let target := NativeSoftBodyGroupGrid.branch v spine i
            let id := NativeSoftBodyGroupOwner.owner physical target 0
            let cut := NativeSoftBodyWarmChronology.cut v spine b middle.reading
            NativeSoftBodyBracketHeader.At archive.last.2 id (NativeWarmHook.pitch target)
              early.reading.event.key late.reading.event.key cut := by
  let out := NativeRetainedQuotedAgenda.run q p D δ ε slot (route) compare
  rcases NativeRetainedQuotedAgenda.last_grid q p D δ ε slot (route) compare with cold|⟨last,seen,saved⟩
  · exact .inl cold
  obtain ⟨physical,lookup,⟨read,reserve,valid⟩,agrees,covers,all⟩ := saved (regular q p D δ ε slot offers last)
  refine .inr ⟨last,seen,physical,?_⟩
  intro v spine early middle late a b c i sequence ea eb ec shallow before after target id cut
  exact NativeSoftBodyBracketHeader.known physical valid lookup _ agrees covers v spine
    (NativeSoftBodyWarmChronology.recorded last) all early middle late sequence a b c ea eb ec i shallow before after

end UndirectedSSSP.NativeSoftBodyRetainedGrid
