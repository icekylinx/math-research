import NativeSoftBodyActiveFrames

/-! Erased evidence that the slices of a retained descent really contain
the selected observation. A packed equal-width route embeds a callback
through each branch of its actual frame. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyObservedPath
open NativeCuts (Cut)
open NativeCutPatches (Path Visit Index)
open NativeSoftBodyActiveFrames (Position)
open NativeClockMachine (Frame Parent)
open NativeColdTerminal (Route)
open NativeSchedule (Plan lowerCut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Occurs (idx : Index g) (lo : ℝ) (hi : Cut ℝ) (v : Visit g) : Prop :=
  ∃plan : Plan Unit g lo hi,v∈(NativeCutPatches.run plan idx v.event.serial ()).2

def Packed (pos : NativeCappedPatchedPaths.Position full g) (p : Parent k) : Prop :=
  ∀v,Occurs pos.widths p.lo p.hi v → ∃lo hi,Occurs (NativeCutPatches.index full) lo hi ⟨v.event,pos.frame.wrap v.path⟩

def Embeds (pos : Position full g) (p : Parent k) : Prop := Packed pos.toPosition p

theorem origin (src : NativeSoftBodyActiveFrames.Source g) (p : Parent k) :
    Embeds (NativeSoftBodyActiveFrames.origin g src) p := fun _ seen => ⟨_,_,seen⟩

private theorem within {v : Visit g} {idx : Index g} {l h a b}
    (start : l≤a) (end_ : b.Included h) (fire : Occurs idx a b v) : Occurs idx l h v := by
  obtain ⟨plan,seen⟩ := fire
  exact ⟨.within (NativeSchedule.open_le start) plan end_,seen⟩

private theorem left {l r : MarkTree.Tree ℝ} {f : Frame w} {pos : NativeCappedPatchedPaths.Position full (.join l w r)}
    (above : Packed pos (.localCell f)) (fit : f.slice.rightCut.Admits f.slice.lower) :
    Packed (pos.left f) (.localCell f) := by
  obtain ⟨idx,fr⟩ := pos
  cases idx with
  | node lw rw li ri =>
    intro v fired
    obtain ⟨plan,seen⟩ := fired
    let visit := v.left f.slice lw rw
    apply above visit
    refine ⟨.cell f.slice plan (.skip (NativeSchedule.openBelow fit)),?_⟩
    change visit ∈ (NativeCutPatches.run plan li v.event.serial ()).2.map (Visit.left f.slice lw rw) ++ []
    exact List.mem_append_left _ (List.mem_map_of_mem (f:=Visit.left f.slice lw rw) seen)

private theorem right {l r : MarkTree.Tree ℝ} {f : Frame w} {pos : NativeCappedPatchedPaths.Position full (.join l w r)}
    (above : Packed pos (.localCell f)) (fit : f.slice.rightCut.Admits f.slice.lower) :
    Packed (pos.right f) (.localCell f) := by
  obtain ⟨idx,fr⟩ := pos
  cases idx with
  | node lw rw li ri =>
    intro v fired
    obtain ⟨plan,seen⟩ := fired
    let visit := v.right f.slice lw rw
    apply above visit
    refine ⟨.cell f.slice (.skip (NativeSchedule.openBelow fit)) plan,?_⟩
    change visit ∈ [] ++ (NativeCutPatches.run plan ri (v.event.serial+0) ()).2.map (Visit.right f.slice lw rw)
    exact List.mem_append_right _ (List.mem_map_of_mem (f:=Visit.right f.slice lw rw) seen)

theorem packed_down (f : Frame w) (route : Route w g t) (pos : NativeCappedPatchedPaths.Position full g) {p : Parent k}
    (prior : Packed pos p) (start : p.lo≤f.slice.lower) (end_ : f.slice.rightCut.Included p.hi)
    (fit : f.slice.rightCut.Admits f.slice.lower) : Packed (NativeCappedPatchedPaths.down f route pos) (.localCell f) := by
  induction route with
  | here => exact fun v seen => prior v (within start end_ seen)
  | left _ ih => exact left (ih pos prior) fit
  | right _ ih => exact right (ih pos prior) fit

private theorem down_position (f : Frame w) (route : Route w g t) (pos : Position full g) :
    (NativeSoftBodyActiveFrames.down f route pos).toPosition=NativeCappedPatchedPaths.down f route pos.toPosition := by
  have left_ {l r} (x : Position full (.join l w r)) : (x.left f).toPosition=x.toPosition.left f := by
    obtain ⟨⟨idx,fr⟩,rest⟩ := x; cases idx; rfl
  have right_ {l r} (x : Position full (.join l w r)) : (x.right f).toPosition=x.toPosition.right f := by
    obtain ⟨⟨idx,fr⟩,rest⟩ := x; cases idx; rfl
  induction route with
  | here => rfl
  | left _ ih => exact (left_ _).trans (congrArg (·.left f) (ih pos))
  | right _ ih => exact (right_ _).trans (congrArg (·.right f) (ih pos))

theorem down (f : Frame w) (route : Route w g t) (pos : Position full g) {p : Parent k}
    (prior : Embeds pos p) (start : p.lo≤f.slice.lower) (end_ : f.slice.rightCut.Included p.hi)
    (fit : f.slice.rightCut.Admits f.slice.lower) : Embeds (NativeSoftBodyActiveFrames.down f route pos) (.localCell f) := by
  unfold Embeds
  rw [down_position]
  exact packed_down f route pos.toPosition prior start end_ fit

theorem packed_observed (pos : NativeCappedPatchedPaths.Position full (.vertex b)) {p : Parent k} (prior : Packed pos p)
    (event : ProxyCalendar.Fire) (inWin : NativeSchedule.Contains p.lo p.hi event.key) :
    ∃lo hi,Occurs (NativeCutPatches.index full) lo hi ⟨event,NativeCappedPatchedPaths.leaf pos p.hi⟩ := by
  apply prior ⟨event,.leaf b p.hi⟩
  let plan : Plan Unit (.vertex b) p.lo p.hi :=
    .leaf b (NativeSchedule.openBelow (p.hi.downward inWin.1 inWin.2)) ⟨fun _ => some event,fun _ _ => ()⟩
  refine ⟨plan,?_⟩
  simp [plan,NativeCutPatches.run,inWin]

theorem observed (pos : Position full (.vertex b)) {p : Parent k} (prior : Embeds pos p)
    (event : ProxyCalendar.Fire) (inWin : NativeSchedule.Contains p.lo p.hi event.key) :
    ∃lo hi,Occurs (NativeCutPatches.index full) lo hi ⟨event,NativeCappedPatchedPaths.leaf pos.toPosition p.hi⟩ :=
  packed_observed pos.toPosition prior event inWin

end UndirectedSSSP.NativeSoftBodyObservedPath
