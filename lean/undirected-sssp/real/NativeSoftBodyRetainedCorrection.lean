import NativeSoftBodyRetainedGrid
import NativeSoftBodyOffStackKey

/-! A real mixed-solve root supplies both boundaries of a saved-key
comparison. Between two shallower exits, the intervening deep callback
orders their dispatch cuts. The retained donor can absorb sparse decreases
through that interval without repeating a corrected rejection. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeSoftBodyRetainedCorrection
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

open NativeSoftBodyOffStackKey (observation after)
open NativeSoftBodyWarmChronology (cut)
open NativeSoftBodyWarmOpenings (Header)
open NativeSoftBodyFusedRoster (target)
open NativeWarmKeys (exactKey)
open NativeWarmPaths (Spine)
open NativeSchedule (Positioned)
open NativePhysicalCalendar (Sample)

private theorem positioned {xs : List (Sample A T g)} (history : NativeCappedCutSpans.Span
    (NativeCappedCutSpans.Window ⟨id,id⟩ lo hi) [] xs) (x : Sample A T g) (mem : x∈xs) : Positioned lo hi x.reading := by
  obtain ⟨ds,eq,each,_⟩ := history.pieces
  rw [List.append_nil] at eq
  obtain ⟨r,good,same⟩ := each _ (eq ▸ mem)
  rw [same];exact good

def Complete (e : Entry q p D δ ε slot (route)) (archive : NativeSoftBodyWarmArchive.Archive) : Prop :=
  let quoted := (route) e.job e.listed
  let tree := NativeQuotedMemoryService.tree q p D δ ε slot quoted e.job e.listed
  ∃physical : NativeColdGeometry.View H none tree,
    ∀(v : NativeVirtualTree.View tree) (spine : Spine v.tree) (i : Fin spine.width)
      (early past pivot now late : Sample H H tree) (a x c y z : Site v.tree),
      [late,now,pivot,past,early].Sublist (readings e) →
      v.site a=early.reading.address → v.site x=past.reading.address → v.site c=pivot.reading.address →
      v.site y=now.reading.address → v.site z=late.reading.address →
      i.val<spine.position a → spine.position x≤i.val → i.val<spine.position c →
      spine.position y≤i.val → i.val<spine.position z →
      let branch := NativeSoftBodyGroupGrid.branch v spine i
      let id := NativeSoftBodyGroupOwner.owner physical branch 0
      let leaf := target spine i
      let pastCut := cut v spine x past.reading
      let width := NativeWarmHook.pitch branch
      ∃(j : Fin archive.last.1) (header : Header),j.val=id ∧ archive.last.2.headers.get j=some header ∧
        ∀(raw : ℝ) (updates : List ℝ),
          NativeWarmKeys.tentativeKey (NativeWarmCorrection.tentative (NativeWarmHook.side leaf.group) width raw)≤
            exactKey (observation v spine x past.reading) → ¬pastCut.Admits raw →
          let next := after header (NativeWarmHook.side leaf.group) (spine.position leaf.site) width raw pastCut updates
          next.key≤exactKey (observation v spine y now.reading) →
            ¬(now.reading.cut (v.site leaf.site)).Admits next.minimum → next.status.uncorrected=true

theorem computed (e : Entry q p D δ ε slot (route)) (archive : NativeSoftBodyWarmArchive.Archive)
    (issued : NativeRetainedQuotedAgenda.HeaderGrid q p D δ ε slot (route) e archive) :
    Complete q p D δ ε slot offers e archive := by
  obtain ⟨physical,lookup,⟨_,_,numbered⟩,same,covers,all⟩ := issued (NativeSoftBodyRetainedGrid.regular q p D δ ε slot offers e)
  refine ⟨physical,?_⟩
  intro v spine i early past pivot now late a x c y z sequence aa xx cc yy zz deep shallow inside low below branch id leaf pastCut width
  have first : [pivot,past,early].Sublist (readings e) := by
    apply List.Sublist.trans _ sequence
    exact .cons _ (.cons _ (List.Sublist.refl _))
  have second : [late,now,pivot].Sublist (readings e) := by
    apply List.Sublist.trans _ sequence
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
  have history := NativeSoftBodyWarmChronology.recorded e
  have grid := NativeSoftBodyBracketHeader.known physical numbered lookup _ same covers v spine history all
  exact NativeSoftBodyOffStackKey.compared v spine i _ id past.reading now.reading x y xx yy
    (positioned history past (sequence.subset (by simp))) (positioned history now (sequence.subset (by simp)))
    shallow low width early.reading.event.key pivot.reading.event.key late.reading.event.key
    (grid early past pivot first a x c aa xx cc i shallow deep inside)
    (grid pivot now late second c y z cc yy zz i low inside below)

theorem run (compare : DecidableLE ℝ) :
    let out := NativeRetainedQuotedAgenda.run q p D δ ε slot (route) compare
    (out.opened=[] ∧ out.carry.warm.last=NativeSoftBodyWarmArchive.empty.last) ∨
      ∃e,out.opened.getLast?=some e ∧ Complete q p D δ ε slot offers e out.carry.warm := by
  rcases NativeRetainedQuotedAgenda.last_grid q p D δ ε slot (route) compare with cold|⟨e,last,grid⟩
  · exact .inl cold
  · exact .inr ⟨e,last,computed q p D δ ε slot offers e _ grid⟩

theorem forEach (compare : DecidableLE ℝ) (e : Entry q p D δ ε slot (route))
    (occurred : e∈(NativeRetainedQuotedAgenda.run q p D δ ε slot (route) compare).opened) :
    ∃k,k≤(L).jobs.length ∧
      let archive := NativeRetainedQuotedAgenda.atPrefix q p D δ ε slot (route) compare k
      archive.1=some e ∧ Complete q p D δ ε slot offers e archive.2 := by
  obtain ⟨k,limit,last,grid⟩ := NativeRetainedQuotedAgenda.each_grid q p D δ ε slot (route) compare e occurred
  exact ⟨k,limit,last,computed q p D δ ε slot offers e _ grid⟩

end UndirectedSSSP.NativeSoftBodyRetainedCorrection
