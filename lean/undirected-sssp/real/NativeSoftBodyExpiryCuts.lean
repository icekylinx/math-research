import NativeCappedCutFrames

/-! The first changed occurrence releases its complete old slice at each
physical ticket site of the exited child.  These statements use the cuts
recorded by the native capped child services, including unnamed leaves. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyExpiryCuts
open scoped NNReal
open NativeCappedCutSpans (Window OrderedPath)
open NativeCappedCutFrames (During)
open NativeClockMachine (Frame Parent)
open NativeClockPhysical (Path)
open NativeColdProgram (Program Group)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeCappedShape (embed)
open NativeCuts (Cut)
open NativePhysicalCalendar (Sample)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

theorem temporal (path : Path full t) (faith : NativeCappedRouteCuts.Faithful path)
    (cap : Cut ℝ) {lo : ℝ} {hi : Cut ℝ} (apart : cap.Included (NativeSchedule.lowerCut lo))
    {a : Sample A T full} (during : Window path lo hi a) (x : Site t) :
    cap.Included (a.reading.cut (path.embed x)) := by
  obtain ⟨r,inside,eq⟩ := during
  rw [eq]
  change cap.Included (path.lift r.cut (path.embed x))
  rw [faith]
  exact apart.inc_trans (NativeCappedCutSpans.bounds r inside x).1

theorem laterFrame (path : Path full t) (mono : OrderedPath path)
    (win : Parent tag) (f : Frame w) (fs : List (Frame w))
    (ordered : NativeClockMachine.Ordered win (f :: fs))
    {next : Frame w} (seen : next ∈ fs) {a : Sample A T full}
    (during : Window path next.slice.lower next.slice.rightCut a) (x : Site t) :
    f.slice.rightCut.Included (a.reading.cut (path.embed x)) :=
  temporal path mono.2 _ ((List.pairwise_cons.mp ordered.forward).1 next seen) during x

theorem laterChild (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
    (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A)
    (roster : NativeCappedShape.Roster slots leaders g name)
    (layout : NativeCappedTemporalLayout.GroupData slots g name)
    (path : Path full t) (mono : OrderedPath path) (f : Frame g.width)
    (i j : Fin (g.count+1))
    (next : NativeCappedFenceSweep.Following (g.directory.bounds.get i) (g.directory.bounds.get j))
    {a : Sample A T full} (during : During g path f j a)
    (x : Site (g.target i)) :
    a.reading.cut (path.embed (embed (g.route i) x)) = f.slice.rightCut := by
  obtain ⟨r,_,eq⟩ := during
  have less := NativeCappedCutFrames.ordinal slots leaders g name roster i j next
  have ranks := NativeCappedRouteOrder.physical slots g name layout i j less
  rw [eq]
  exact NativeCappedRouteCuts.earlier f (g.route j) path mono.2 r.cut
    (by rintro ⟨y,hy⟩;exact (ranks x y).ne (congrArg OrderedCuts.rank hy.symm))
    r.address (ranks x r.address)

end UndirectedSSSP.NativeSoftBodyExpiryCuts
