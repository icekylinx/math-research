import NativeSoftBodyMatchedChronology
import NativeSoftBodyFusedTraversal

/-! Retain both the old tagged ancestor and the future whole-subtree cut
on the actual chronological frame register. These predicates refer to the
wrapped native path produced by the capped interpreter at its selected leaf. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMatchedFrames
open NativeSoftBodyMatchedChronology (Advances Bounded)
open NativeCappedPatchedPaths (Position down)
open NativeColdTerminal (Route)
open NativeCutPatches (Path)
open NativeClockMachine (Frame)
open NativeSchedule (lowerCut)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Preserves (p : Position g t) :=
  ∀ a b : Path t,Advances a b → Advances (p.frame.wrap a) (p.frame.wrap b)

theorem origin (t : MarkTree.Tree ℝ) : Preserves (NativeCappedPatchedPaths.origin t) := fun _ _ yes => yes

theorem left (pos : Position g (.join l w r)) (f : Frame w) (old : Preserves pos) :
    Preserves (pos.left f) := by
  obtain ⟨idx,frame⟩ := pos
  cases idx with
  | node lw rw li ri =>
    intro a b move
    exact old _ _ (NativeSoftBodyMatchedChronology.left_lift f.slice lw rw a b move)

theorem right (pos : Position g (.join l w r)) (f : Frame w) (old : Preserves pos) :
    Preserves (pos.right f) := by
  obtain ⟨idx,frame⟩ := pos
  cases idx with
  | node lw rw li ri =>
    intro a b move
    exact old _ _ (NativeSoftBodyMatchedChronology.right_lift f.slice lw rw a b move)

theorem descend (f : Frame w) (route : Route w t u) (pos : Position g t) (old : Preserves pos) :
    Preserves (down f route pos) := by
  induction route with
  | here => exact old
  | left r ih => exact left (down f r pos) f (ih pos old)
  | right r ih => exact right (down f r pos) f (ih pos old)

def Window (pos : Position g t) (lo : ℝ) (hi : Cut ℝ) (sample : Path g) :=
  ∃ inner : Path t,sample=pos.frame.wrap inner ∧ Bounded inner hi ∧
    ∀x,(lowerCut lo).Included (inner.cuts x)

theorem terminal {b : Bool} (pos : Position g (.vertex b)) (lo : ℝ) (hi : Cut ℝ)
    (span : (lowerCut lo).Included hi) :
    Window pos lo hi (NativeCappedPatchedPaths.leaf pos hi) :=
  by
    refine ⟨.leaf b hi,rfl,?_,fun _ => span⟩
    intro child e
    cases e

theorem widen (pos : Position g t) (x : Path g) (within : Window pos a cap x)
    (early : lo≤a) (later : cap.Included hi) : Window pos lo hi x := by
  obtain ⟨path,actual,tops,floors⟩ := within
  exact ⟨path,actual,fun {_} e f stamp => (tops e f stamp).inc_trans later,
    fun y => (NativeSchedule.open_le early).inc_trans (floors y)⟩

theorem time (pos : Position g t) (regular : Preserves pos) (a b : Path g)
    (old : Window pos lo cap a) (next : Window pos start hi b)
    (separated : cap.Included (lowerCut start)) : Advances a b := by
  obtain ⟨p,rfl,upper,_⟩ := old
  obtain ⟨q,rfl,_,lower⟩ := next
  apply regular
  intro child edge face seen
  exact .inr (fun x => (upper edge face seen).inc_trans (separated.inc_trans (lower (edge.embed x))))

theorem fromLeft (pos : Position g (.join l w r)) (f : Frame w) (x : Path g)
    (old : Window (pos.left f) f.slice.lower f.slice.rightCut x) :
    Window pos f.slice.lower f.slice.rightCut x := by
  obtain ⟨idx,frame⟩ := pos
  cases idx with
  | node lw rw li ri =>
    obtain ⟨p,seen,upper,lower⟩ := old
    refine ⟨.left f.slice lw rw p,seen,NativeSoftBodyMatchedChronology.bounded_left f.slice lw rw p upper,?_⟩
    intro y
    cases y with
    | left z => exact lower z
    | right => exact Cut.inc_refl _

theorem fromRight (pos : Position g (.join l w r)) (f : Frame w) (x : Path g)
    (span : (lowerCut f.slice.lower).Included f.slice.rightCut)
    (old : Window (pos.right f) f.slice.lower f.slice.rightCut x) :
    Window pos f.slice.lower f.slice.rightCut x := by
  obtain ⟨idx,frame⟩ := pos
  cases idx with
  | node lw rw li ri =>
    obtain ⟨p,seen,upper,lower⟩ := old
    refine ⟨.right f.slice lw rw p,seen,NativeSoftBodyMatchedChronology.bounded_right f.slice lw rw p upper,?_⟩
    intro y
    cases y with
    | left => exact span
    | right z => exact lower z

theorem parent (f : Frame w) (route : Route w t u) (pos : Position g t) (x : Path g)
    (span : (lowerCut f.slice.lower).Included f.slice.rightCut)
    (old : Window (down f route pos) f.slice.lower f.slice.rightCut x) :
    Window pos f.slice.lower f.slice.rightCut x := by
  induction route with
  | here => exact old
  | left route ih => exact ih pos (fromLeft (down f route pos) f x old)
  | right route ih => exact ih pos (fromRight (down f route pos) f x span old)

end UndirectedSSSP.NativeSoftBodyMatchedFrames
