import NativeSoftBodyGroupGrid
import NativeSoftBodyHeaderPresence

/-! Recover the actual indexed header used for a hanging branch. The
shallower dispatch is open, lies strictly past the initial floor, and
uses the permanent grid and cap of that same saved packet. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyBracketHeader
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyObservedGrid (Seen)
open NativeSoftBodyHeaderFields (Agrees fields)
open NativeSoftBodyHeaderPresence (Covers)
open NativeSoftBodyWarmProgram (Page)
open NativeSoftBodyWarmOpenings (Header)
open NativeSoftBodyGroupGrid (branch)
open NativeSoftBodyWarmChronology (cut)
open NativeCappedCutSpans (Span Window)
open NativeWarmPaths (Spine)
open NativeAlignment (OnGrid)
open NativePhysicalCalendar (Sample)
open NativeColdGeometry (View)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure At (page : Page room) (id : Nat) (w early late : ℝ) (cut : Cut ℝ) : Prop where
  read : ∃(j : Fin room),j.val=id ∧ ∃header,page.headers.get j=some header ∧
    header.origin≤early ∧ late≤header.cap ∧ header.floor<cut.endpoint ∧ OnGrid header.origin w cut.endpoint
  ordinary : cut=NativeSchedule.lowerCut cut.endpoint
  earlier : early<cut.endpoint
  later : cut.endpoint≤late

theorem known (physical : View K none t) (numbered : NativeColdRegistration.Valid rd reserve 0 0 physical)
    (lookup : Nat → Option Row) (page : Page room) (same : Agrees lookup page) (covers : Covers lookup page)
    (v : NativeVirtualTree.View t) (spine : Spine v.tree)
    {xs : List (Sample A T t)} {lo : ℝ} {hi : Cut ℝ} (history : Span (Window ⟨id,id⟩ lo hi) [] xs)
    (samples : ∀r∈xs,Seen lookup none 0 physical lo hi r.reading)
    (early middle late : Sample A T t) (order : [late,middle,early].Sublist xs)
    (a b c : Site v.tree) (old : v.site a=early.reading.address) (here : v.site b=middle.reading.address)
    (next : v.site c=late.reading.address) (i : Fin spine.width)
    (shallow : spine.position b≤i.val) (prior : i.val<spine.position a) (future : i.val<spine.position c) :
    let target := branch v spine i
    let id := NativeSoftBodyGroupOwner.owner physical target 0
    At page id (NativeWarmHook.pitch target) early.reading.event.key late.reading.event.key (cut v spine b middle.reading) := by
  intro target id
  let w := NativeWarmHook.pitch target
  obtain ⟨_,m,published,ordinary,grid,lower,upper⟩ := NativeSoftBodyGroupGrid.deep physical numbered lookup v spine history samples
    early middle late order a b c old here next i shallow prior future
  change lookup id=some (w,m) at published
  obtain ⟨j,stored,present⟩ := covers id _ published
  obtain ⟨header,returned⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨width,contents,bounded⟩ := same j header returned
  rw [stored] at contents
  obtain ⟨rfl,equal⟩ := Prod.mk.inj (Option.some.inj (contents.symm.trans published))
  have atOrigin : header.origin=m.origin := congrArg NativeSoftBodyPacketLifetime.Stamp.origin equal
  have atCap : header.cap=m.cap := congrArg NativeSoftBodyPacketLifetime.Stamp.cap equal
  have inside (r : Sample A T t) (member : r∈xs) (ins : NativeSoftBodyGroupPacket.Inside target r.reading.address) :
      m.origin≤r.reading.event.key ∧ r.reading.event.key≤m.cap := by
    have seen := samples r member
    obtain ⟨z,held,low,high⟩ := NativeSoftBodyClockTrail.read seen.trail
      (NativeSoftBodyGroupOwner.root physical target r.reading.address ins seen.live).2
    have eq : z=m := congrArg Prod.snd (Option.some.inj (held.symm.trans published))
    exact eq ▸ ⟨low,high⟩
  have first := (inside early (order.subset (by simp)) (old ▸ (NativeSoftBodyGroupGrid.inside v spine i a).mpr prior)).1
  have last := (inside late (order.subset (by simp)) (next ▸ (NativeSoftBodyGroupGrid.inside v spine i c).mpr future)).2
  rw [←atOrigin] at grid first
  rw [←atCap] at last
  exact ⟨⟨j,stored,header,returned,first,last,NativeSoftBodyColdFloor.ordinary bounded grid (first.trans_lt lower),grid⟩,
    ordinary,lower,upper⟩

end UndirectedSSSP.NativeSoftBodyBracketHeader
