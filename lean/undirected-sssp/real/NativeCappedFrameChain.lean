import NativeCappedCheckpoint
import NativeCappedPause

/-! Carry the saved child frontier across the sequence of real clipped
cells. Each frame starts at the previous frame's endpoint. A group
whose cap frame is present leaves an empty list and all physical
children retired, even if further frames are appended. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedFrameChain

open scoped NNReal
open NativeColdOrder (Acc Service)
open NativeColdPhysical (State)
open NativeColdProgram (Loop fee)
open NativeColdPivot (Directory Pivot)
open NativeColdIntervals (Range)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeCappedSpatial (MemoOK Local Untouched Done)
open NativeCappedResidency (Returned)
open NativeCappedCheckpoint (Stored)
open NativeCappedContacts (Chain)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T M V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (places : NativeCappedBands.Located bands slots leaders d)
variable (owns : Fin (m+1) → A → Prop) (named : ∀i,owns i (places.names i))
variable (valid : ℝ → MemoOK A M m) (local_ : ∀b,Local owns (valid b))
variable (visits : (f : Frame w) → Service A T g h m M)

structure Laws (f : Frame w) : Prop where
  fresh : ∀p : Pivot A h m,f.slice.Contains p.key → ∀s,Untouched owns p.index s.store.machine.finished →
    Returned owns (valid f.slice.rightCut.endpoint) p.index s ((visits f).visit p.index ((visits f).first p) s)
  saved : ∀i mem s,valid f.slice.lower i mem s.store.machine.finished →
    Returned owns (valid f.slice.rightCut.endpoint) i s ((visits f).visit i mem s)
  freshEnd : NativeColdForce.finalCell f=true → ∀p : Pivot A h m,f.slice.Contains p.key → ∀s,Untouched owns p.index s.store.machine.finished →
    ((visits f).visit p.index ((visits f).first p) s).2=none
  savedEnd : NativeColdForce.finalCell f=true → ∀i mem s,valid f.slice.lower i mem s.store.machine.finished →
    ((visits f).visit i mem s).2=none

omit [DecidableEq A] in
theorem retired {i : Fin (m+1)} {s : State A T g h} {out : State A T g h × Option M} {ok : MemoOK A M m}
    (result : Returned owns ok i s out) (none_ : out.2=none) :
    ∀j x,owns j x → out.1.store.machine.finished x=NativeCappedEffects.bit (j=i) (s.store.machine.finished x) := by
  have done_ := result.2
  rw [none_] at done_
  intro j x hx
  by_cases eq : j=i
  · subst j;rw [NativeCappedEffects.yes rfl];exact done_ x hx
  · exact (result.1 j eq x hx).trans (NativeCappedEffects.no eq _).symm

theorem empty (fs : List (Frame w)) (s : Loop A T g h m M) (end_ : s.items=[]) :
    let out := NativeCappedProgram.frames slots leaders gaps d visits fs s
    out.items=[] ∧ out.physical.store.machine.finished=s.physical.store.machine.finished := by
  induction fs generalizing s with
  | nil => exact ⟨end_,rfl⟩
  | cons f fs ih =>
    let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d (visits f) s.items s.opened s.physical
    let next : Loop A T g h m M := ⟨fee out.1.state (1+s.items.length+out.1.served+out.2.length),out.1.opened,out.2⟩
    have none_ : next.items=[] := by change (NativeCappedSweep.frame _ _ _ s.items _ _).2=[];rw [end_];rfl
    have same : next.physical.store.machine.finished=s.physical.store.machine.finished := by
      change (NativeCappedSweep.frame _ _ _ s.items _ _).1.state.store.machine.finished=_;rw [end_];rfl
    obtain ⟨items,flags⟩ := ih next none_
    exact ⟨items,flags.trans same⟩

include named local_
theorem frames (fs : List (Frame w)) (lo hi : ℝ) (chain : Chain lo hi (fs.map Frame.slice))
    (laws : ∀f∈fs,Laws owns valid visits f) (s : Loop A T g h m M)
    (prior : Stored bands owns (valid lo) s.opened s.items s.physical.store.machine.finished) :
    let out := NativeCappedProgram.frames slots leaders gaps d visits fs s
    Stored bands owns (valid hi) out.opened out.items out.physical.store.machine.finished ∧
      ((∃f∈fs,NativeColdForce.finalCell f=true) → out.items=[] ∧ ∀i,Done owns i out.physical.store.machine.finished) := by
  induction fs generalizing lo s with
  | nil =>
    cases chain
    exact ⟨prior,by simp⟩
  | cons f tail ih =>
    cases chain with
    | cons _ cont =>
      have law := laws f List.mem_cons_self
      obtain ⟨xs,raw,before⟩ := prior
      let a : Acc A T g h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
      have old : NativeCappedSavedRoster.Valid owns (valid f.slice.lower) xs a :=
        fun i => (NativeCappedCheckpoint.same owns _ i _ a).mp (before i)
      let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d (visits f) s.items s.opened s.physical
      let next : Loop A T g h m M := ⟨fee out.1.state (1+s.items.length+out.1.served+out.2.length),out.1.opened,out.2⟩
      have coherent : Stored bands owns (valid f.slice.rightCut.endpoint) next.opened next.items next.physical.store.machine.finished := by
        obtain ⟨ys,actual,formed⟩ := NativeCappedFrameState.frame bands slots leaders gaps d places.indexed f owns (valid f.slice.lower)
          (valid f.slice.rightCut.endpoint) (local_ _) (local_ _) (visits f) law.fresh law.saved xs s.opened s.physical old
        dsimp only [next,out,fee];rw [raw]
        exact ⟨ys,actual,fun i => (NativeCappedCheckpoint.same owns _ i _ _).mpr (formed i)⟩
      have later := ih _ cont (fun x mem => laws x (List.mem_cons_of_mem f mem)) next coherent
      refine ⟨later.1,?_⟩
      rintro ⟨p,present,final_⟩
      rcases List.mem_cons.mp present with eq|after_
      · subst p
        have now := NativeCappedCloseState.frame bands slots leaders gaps d places f owns named (valid f.slice.lower) (local_ _)
          (visits f) final_
          (fun p h live fresh => ⟨law.freshEnd final_ p h live fresh,retired owns (law.fresh p h live fresh) (law.freshEnd final_ p h live fresh)⟩)
          (fun i mem live ready => ⟨law.savedEnd final_ i mem live ready,retired owns (law.saved i mem live ready) (law.savedEnd final_ i mem live ready)⟩)
          xs s.opened s.physical old
        have closed : next.items=[] := by dsimp only [next,out];rw [raw];exact now.1
        have served : ∀i,Done owns i next.physical.store.machine.finished := by dsimp only [next,out,fee];rw [raw];exact now.2
        have stop := empty slots leaders gaps d visits tail next closed
        exact ⟨stop.1,fun i x mem => (congrFun stop.2 x).trans (served i x mem)⟩
      · exact later.2 ⟨p,after_,final_⟩

end UndirectedSSSP.NativeCappedFrameChain
