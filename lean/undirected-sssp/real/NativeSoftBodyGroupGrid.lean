import NativeSoftBodyBracketGrid
import NativeSoftBodyWarmChronology

/-! At every deeper hanging branch witnessed before and after a shallower
exit, the observed cut is the ordinary boundary of the branch's own
permanent grid. The indexed frame-owner directory selects that packet. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGroupGrid
open NativeClockGaps (Anchors)
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyObservedGrid (Seen)
open NativeSoftBodyGroupPacket (Inside)
open NativeSoftBodyWarmChronology (cut)
open NativeCappedCutSpans (Span Window)
open NativePhysicalCalendar (Sample)
open NativeWarmPaths (Spine)
open NativeAlignment (OnGrid)
open NativeSchedule (Reading Positioned lowerCut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def branch (v : NativeVirtualTree.View t) (spine : Spine v.tree) (i : Fin spine.width) :=
  NativeSoftBodyFusedRegions.lift v (NativeSoftBodyFusedRoster.target spine i).group

theorem inside (v : NativeVirtualTree.View t) (spine : Spine v.tree) (i : Fin spine.width) (x : Site v.tree) :
    Inside (branch v spine i) (v.site x) ↔ i.val<spine.position x :=
  (NativeSoftBodyGroupPacket.lifted ..).trans (NativeSoftBodyGroupPacket.depth spine i x)

theorem deep (physical : NativeColdGeometry.View K none t) (numbered : NativeColdRegistration.Valid rd reserve 0 0 physical)
    (lookup : Nat → Option Row) (v : NativeVirtualTree.View t) (spine : Spine v.tree)
    {xs : List (Sample A T t)} {lo : ℝ} {hi : NativeCuts.Cut ℝ}
    (history : Span (Window ⟨id,id⟩ lo hi) [] xs) (samples : ∀r∈xs,Seen lookup none 0 physical lo hi r.reading)
    (early middle late : Sample A T t) (order : [late,middle,early].Sublist xs)
    (a b c : Site v.tree) (old : v.site a=early.reading.address) (at_ : v.site b=middle.reading.address)
    (next : v.site c=late.reading.address) (i : Fin spine.width)
    (shallow : spine.position b≤i.val) (prior : i.val<spine.position a) (future : i.val<spine.position c) :
    let target := branch v spine i
    let idx := NativeSoftBodyGroupOwner.owner physical target 0
    let dir := NativeCappedFrameOwners.build physical (NativeCutPatches.index t)
    let current := cut v spine b middle.reading
    dir[(NativeGroupLookup.box target (NativeCutPatches.index t) 0).middle]?=some idx ∧
      ∃m,lookup idx=some (NativeWarmHook.pitch target,m) ∧ current=lowerCut current.endpoint ∧
        OnGrid m.origin (NativeWarmHook.pitch target) current.endpoint ∧ early.reading.event.key<current.endpoint ∧ current.endpoint≤late.reading.event.key := by
  have firstIn : early∈xs := order.subset (by simp)
  have midIn : middle∈xs := order.subset (by simp)
  have lastIn : late∈xs := order.subset (by simp)
  have ins : Inside (branch v spine i) early.reading.address := old ▸ (inside v spine i a).mpr prior
  have ins' : Inside (branch v spine i) late.reading.address := next ▸ (inside v spine i c).mpr future
  have off : ¬Inside (branch v spine i) middle.reading.address := by
    rw [←at_,inside];exact Nat.not_lt.mpr shallow
  have bounds := NativeSoftBodyWarmChronology.bracket v spine history early middle late order a b c old at_ next
    (shallow.trans_lt prior) (shallow.trans_lt future)
  obtain ⟨ds,eq,each,_⟩ := history.pieces
  rw [List.append_nil] at eq
  have positioned : Positioned lo hi middle.reading := by
    obtain ⟨r,ok,same⟩ := each middle (eq ▸ midIn)
    rw [same];exact ok
  have asCut := NativeSoftBodyWarmChronology.deeper v spine middle.reading positioned b a at_ (shallow.trans_lt prior)
  rw [old] at asCut
  rw [asCut] at bounds ⊢
  exact ⟨(NativeSoftBodyGroupOwner.root physical _ early.reading.address ins (samples early firstIn).live).1,
    NativeSoftBodyBracketGrid.bracket physical _ numbered _ _ _ (samples early firstIn) (samples middle midIn)
      (samples late lastIn) ins off ins' bounds.1 bounds.2⟩

end UndirectedSSSP.NativeSoftBodyGroupGrid
