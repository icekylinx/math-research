import NativeSoftBodySweepTimeline

/-! Temporal assembly of the actual sparse-service trace. The evaluator's
state at each later frame is the state returned by the preceding real
frame. The witness is erased and never runs a second clock. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyClockTimeline
open NativeSoftBodyFrameTimeline (Tape concat mapped Patch atRoute)
open NativeSoftBodySweepTimeline (Call selections)
open NativeClockMachine (Frame Parent)
open NativeCappedOrderedSweep (Ready)
open NativeSchedule (Plan lowerCut)
open NativeCutPatches (index)
open NativeCuts (Cut)
open NativeColdOffers (Handles)
open NativeColdProgram (Group Program Loop)
open NativeClockGaps (Anchors)
open NativeColdOrder (Service)
open OriginalOutput (Graph)
open MarkTree (Site)
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def silent : Tape g := fun _ => []
def serial : List (Tape g) → Tape g
  | [] => silent
  | t::ts => concat t (serial ts)

def Realizes (g : MarkTree.Tree ℝ) (lo : ℝ) (hi : Cut ℝ) (t : Tape g) : Prop :=
  ∃p : Plan Unit g lo hi,∀s,(NativeCutPatches.run p (index g) s ()).2=t s

theorem none (bound : (lowerCut lo).Included hi) : Realizes g lo hi silent := ⟨.skip bound,fun _ => rfl⟩

theorem extend (first : lo≤a) (last : b.Included hi) (proof : Realizes g a b t) : Realizes g lo hi t := by
  obtain ⟨plan,exact_⟩ := proof
  exact ⟨.within (NativeSchedule.open_le first) plan last,exact_⟩

theorem append (left : Realizes g lo a x) (separated : a.Included (lowerCut b))
    (right : Realizes g b hi y) : Realizes g lo hi (concat x y) := by
  obtain ⟨p,hp⟩ := left;obtain ⟨q,hq⟩ := right
  refine ⟨.next p separated q,fun s => ?_⟩
  simp only [NativeCutPatches.run,hp,hq,concat]

def walk (step : Frame w→U→U) (trace : Frame w→U→Tape g) : List (Frame w)→U→Tape g
  | [],_ => silent
  | f::fs,s => concat (trace f s) (walk step trace fs (step f s))

theorem walk_real (step : Frame w→U→U) (trace : Frame w→U→Tape g) (valid : U→Prop)
    (lo : ℝ) (hi : Cut ℝ) (bound : (lowerCut lo).Included hi) (fs : List (Frame w))
    (inside : ∀f∈fs,lo≤f.slice.lower ∧ f.slice.rightCut.Included hi ∧ f.slice.rightCut.Admits f.slice.lower)
    (order : fs.Pairwise (fun a b => NativeCursorPlan.Before a.slice b.slice))
    (actual : ∀f∈fs,∀s,valid s→Realizes g f.slice.lower f.slice.rightCut (trace f s) ∧ valid (step f s))
    (s : U) (ready : valid s) : Realizes g lo hi (walk step trace fs s) := by
  induction fs generalizing lo s with
  | nil => exact none bound
  | cons f fs ih =>
    obtain ⟨first,next⟩ := actual f List.mem_cons_self s ready
    have at_ := inside f List.mem_cons_self
    cases fs with
    | nil =>
      have close : walk step trace [f] s=trace f s := by funext n;simp [walk,concat,silent]
      rw [close];exact extend at_.1 at_.2.1 first
    | cons j rest =>
      have inJ := inside j (by simp)
      have later := (List.pairwise_cons.mp order).2
      have sub (a) (ha : a∈j::rest) : j.slice.lower≤a.slice.lower ∧ a.slice.rightCut.Included hi ∧ a.slice.rightCut.Admits a.slice.lower := by
        refine ⟨?_,(inside a (List.mem_cons_of_mem _ ha)).2⟩
        rcases List.mem_cons.mp ha with rfl|other
        · rfl
        · exact (lt_of_not_ge ((List.pairwise_cons.mp later).1 a other inJ.2.2)).le
      have tail := ih j.slice.lower ((NativeSchedule.openBelow inJ.2.2).inc_trans inJ.2.1)
        sub later (fun a ha => actual _ (List.mem_cons_of_mem _ ha)) _ next
      exact extend at_.1 (Cut.inc_refl _) (append first ((List.pairwise_cons.mp order).1 j List.mem_cons_self) tail)

private theorem folded {f : Frame w} (ps : List (Patch f t)) :
    NativeSoftBodyFrameTimeline.calls ps=serial (ps.map Patch.tape) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (concat p.tape) ih

variable {A T M V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} [DecidableEq A]
theorem actual_frame (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
    (gr : Group G pts h (Program G pts h k) t) (name : Site t→Option A)
    (roster : NativeCappedShape.Roster slots leaders gr name) (layout : NativeCappedTemporalLayout.GroupData slots gr name)
    (f : Frame gr.width) (fits : (lowerCut f.slice.lower).Included f.slice.rightCut)
    (service : Service A T full h gr.count M) (s : Loop A T full h gr.count M)
    (good : Fin (gr.count+1)→M→Prop) (fresh : ∀p,good p.index (service.first p))
    (ready : Ready gr.directory good gr.range.first.val (gr.range.last.val+1) s.items)
    (trace : Call A T full h gr.count M→Tape t)
    (child : ∀x,good x.index x.memo→∃p : Plan Unit (gr.target x.index) f.slice.lower f.slice.rightCut,
      (atRoute (gr.route x.index) (Patch.payload p)).tape=trace x) :
    Realizes t f.slice.lower f.slice.rightCut (serial ((selections slots leaders gr f service s).map trace)) := by
  let rows := selections slots leaders gr f service s
  let chosen := fun x (h : good x.index x.memo) => Classical.choose (child x h)
  let law := NativeSoftBodySweepTimeline.selection_order slots leaders gr f service s good fresh ready
  let parts := rows.attach.map fun x => atRoute (gr.route x.val.index) (.payload (chosen x.val (law.inside x.val x.property).2))
  obtain ⟨p,each⟩ := NativeSoftBodySweepTimeline.frame slots leaders gr name roster layout f fits service s good fresh ready chosen
  change ∀n,(NativeCutPatches.run p (index t) n ()).2=NativeSoftBodyFrameTimeline.calls parts n at each
  have eq : parts.map Patch.tape=rows.map trace := by
    change (rows.attach.map _).map _=_
    rw [List.map_map,←List.attach_map_val (l:=rows) (f:=trace)]
    apply List.map_congr_left
    intro x mem
    exact Classical.choose_spec (child x.val (law.inside x.val x.property).2)
  exact ⟨p,fun n => (each n).trans (congrFun ((folded parts).trans (congrArg serial eq)) n)⟩

end UndirectedSSSP.NativeSoftBodyClockTimeline
