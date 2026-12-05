import NativeSoftBodyRestrictedObservation
import NativeCappedPatchedPaths

/-! Typed traces for the actual sparse clock traversal. Equal-width routes
lift whole child traces through their original tagged frames. Distinct
parent cells and the two branches of a single cell concatenate their
selected events in the original serial order. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmTimeline

open NativeCuts (Cut)
open NativeCutPatches (Path Visit Index)
open NativeCappedPatchedPaths (Position)
open NativeClockMachine (Frame Parent)
open NativeColdTerminal (Route)
open NativeSchedule (Plan lowerCut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Emits (idx : Index g) (lo : ℝ) (hi : Cut ℝ) (serial : Nat) (xs : List (Visit g)) : Prop :=
  ∃p : Plan Unit g lo hi,(NativeCutPatches.run p idx serial ()).2=xs

theorem idle (idx : Index g) (serial : Nat) (bound : (lowerCut lo).Included hi) :
    Emits idx lo hi serial [] := ⟨.skip bound,rfl⟩

theorem one (b : Bool) (p : Parent k) (e : ProxyCalendar.Fire) (inside : NativeSchedule.Contains p.lo p.hi e.key) :
    Emits (NativeCutPatches.index (.vertex b)) p.lo p.hi e.serial [⟨e,.leaf b p.hi⟩] := by
  let a : Plan Unit (.vertex b) p.lo p.hi :=
    .leaf b (NativeSchedule.openBelow (p.hi.downward inside.1 inside.2)) ⟨fun _ => some e,fun _ _ => ()⟩
  exact ⟨a,by simp [a,NativeCutPatches.run,inside]⟩

theorem widen (before : lo≤a) (after : b.Included hi) (run : Emits idx a b serial xs) : Emits idx lo hi serial xs := by
  obtain ⟨plan,got⟩ := run
  exact ⟨.within (NativeSchedule.open_le before) plan after,got⟩

theorem next (left : Emits idx lo a serial xs) (separate : a.Included (lowerCut b))
    (right : Emits idx b hi (serial+xs.length) ys) : Emits idx lo hi serial (xs++ys) := by
  obtain ⟨l,one⟩ := left
  obtain ⟨r,two⟩ := right
  exact ⟨.next l separate r,by simpa only [NativeCutPatches.run,one] using congrArg (xs++·) two⟩

theorem branches (f : Frame w) (li : Index l) (ri : Index r) (lw : NativeCutPatches.Width l) (rw : NativeCutPatches.Width r)
    (left : Emits li f.slice.lower f.slice.rightCut serial xs)
    (right : Emits ri f.slice.lower f.slice.rightCut (serial+xs.length) ys) :
    Emits (.node lw rw li ri) f.slice.lower f.slice.rightCut serial
      (xs.map (Visit.left f.slice lw rw) ++ ys.map (Visit.right f.slice lw rw)) := by
  obtain ⟨l,one⟩ := left
  obtain ⟨r,two⟩ := right
  refine ⟨.cell f.slice l r,?_⟩
  simp only [NativeCutPatches.run,one,two]

def lift (pos : Position full g) (v : Visit g) : Visit full := ⟨v.event,pos.frame.wrap v.path⟩

def During (pos : Position full g) (p : Parent k) : Prop :=
  ∀serial xs,Emits pos.widths p.lo p.hi serial xs →
    ∃lo hi,Emits (NativeCutPatches.index full) lo hi serial (xs.map (lift pos))

theorem origin (g : MarkTree.Tree ℝ) (p : Parent k) : During (NativeCappedPatchedPaths.origin g) p := by
  intro serial xs h
  refine ⟨p.lo,p.hi,?_⟩
  rw [show lift (NativeCappedPatchedPaths.origin g)=id by rfl,List.map_id]
  exact h

private theorem lbranch {l r : MarkTree.Tree ℝ} {f : Frame w} {pos : Position full (.join l w r)}
    (above : During pos (.localCell f)) (fit : f.slice.rightCut.Admits f.slice.lower) :
    During (pos.left f) (.localCell f) := by
  obtain ⟨idx,fr⟩ := pos
  cases idx with
  | node lw rw li ri =>
    intro serial xs emitted
    have rows := branches f li ri lw rw emitted (idle ri (serial+xs.length) (NativeSchedule.openBelow fit))
    obtain ⟨lo,hi,all⟩ := above serial _ rows
    refine ⟨lo,hi,?_⟩
    simp only [List.map_nil,List.append_nil] at all
    erw [List.map_map] at all
    exact all

private theorem rbranch {l r : MarkTree.Tree ℝ} {f : Frame w} {pos : Position full (.join l w r)}
    (above : During pos (.localCell f)) (fit : f.slice.rightCut.Admits f.slice.lower) :
    During (pos.right f) (.localCell f) := by
  obtain ⟨idx,fr⟩ := pos
  cases idx with
  | node lw rw li ri =>
    intro serial xs emitted
    have rows := branches f li ri lw rw (idle li serial (NativeSchedule.openBelow fit)) emitted
    obtain ⟨lo,hi,all⟩ := above serial _ rows
    refine ⟨lo,hi,?_⟩
    simp only [List.map_nil,List.nil_append] at all
    erw [List.map_map] at all
    exact all

theorem down (f : Frame w) (route : Route w g t) (pos : Position full g) {p : Parent k}
    (above : During pos p) (start : p.lo≤f.slice.lower) (end_ : f.slice.rightCut.Included p.hi)
    (fit : f.slice.rightCut.Admits f.slice.lower) :
    During (NativeCappedPatchedPaths.down f route pos) (.localCell f) := by
  induction route with
  | here => exact fun s xs run => above s xs (widen start end_ run)
  | left _ ih => exact lbranch (ih pos above) fit
  | right _ ih => exact rbranch (ih pos above) fit

theorem observed (pos : Position full (.vertex b)) {p : Parent k} (current : During pos p)
    (event : ProxyCalendar.Fire) (picked : NativeSchedule.Contains p.lo p.hi event.key) :
    ∃lo hi,NativeSoftBodyObservedPath.Occurs (NativeCutPatches.index full) lo hi
      ⟨event,NativeCappedPatchedPaths.leaf pos p.hi⟩ := by
  cases idx : pos.widths with
  | leaf =>
    have run : Emits pos.widths p.lo p.hi event.serial [⟨event,.leaf b p.hi⟩] := by rw [idx];exact one b p event picked
    obtain ⟨lo,hi,plan,events⟩ := current event.serial _ run
    exact ⟨lo,hi,plan,by rw [events];exact List.mem_cons_self⟩

end UndirectedSSSP.NativeSoftBodyWarmTimeline
