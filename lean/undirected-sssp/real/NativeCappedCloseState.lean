import NativeCappedFrameState

/-! At the inclusive cap the running roster closes even after arbitrary
earlier frames. Fresh calls receive untouched physical leaves, and
resumed calls receive exactly the memo invariant of their own child. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedCloseState

open scoped NNReal
open NativeColdOrder (Acc Service hot)
open NativeColdPhysical (State)
open NativeColdPivot (Directory Pivot)
open NativeColdIntervals (Range)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeCappedEffects (Effect Band Finishes Ready)
open NativeCappedFinalRoster (Piece raw idle total area coldArea HotFinishes Isolated)
open NativeCappedSpatial (MemoOK Local Untouched)
open NativeCappedSavedRoster (Valid Pre)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T M V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {zone : Range h} (bands : NativeColdBands.Children zone m)
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (places : NativeCappedBands.Located bands slots leaders d) (f : Frame w)
variable (owns : Fin (m+1) → A → Prop) (named : ∀i,owns i (places.names i))
variable (pre : MemoOK A M m) (local_ : Local owns pre)
variable (serve : Service A T g h m M) (end_ : NativeColdForce.finalCell f=true)
variable (fresh : ∀p : Pivot A h m,f.slice.Contains p.key → ∀s : State A T g h,Untouched owns p.index s.store.machine.finished →
  Finishes owns serve p s)
variable (resident : ∀i mem (s : State A T g h),pre i mem s.store.machine.finished → HotFinishes owns serve i mem s)
include end_ named fresh resident

theorem piece (p : Piece M m) (a : Acc A T g h m M) (valid : Pre owns pre p a) :
    Effect owns (coldArea p) (area p) a (NativeCappedFrameState.step bands slots leaders gaps d f serve p a) := by
  cases p with
  | cold i j ord =>
    exact NativeCappedClosure.scanFrom bands slots leaders gaps d places f end_ owns named serve
      (Untouched owns) (fun _ _ _ eq before x hx => (eq x hx).trans (before x hx))
      fresh _ i j ord a (fun x h => ⟨(valid x h).1,(valid x h).2 _ (named x)⟩) (fun x h => (valid x h).2) le_rfl
  | hot i mem =>
    obtain ⟨none_,mark⟩ := resident i mem a.state valid.2
    refine ⟨fun _ => (NativeCappedEffects.no (id (α:=False)) _).symm,mark,?_⟩
    simp [NativeCappedFrameState.step,raw,hot,none_]

include local_
theorem sweep (xs : List (Piece M m)) (a : Acc A T g h m M) (apart : Isolated xs) (valid : ∀p∈xs,Pre owns pre p a) :
    Effect owns (idle xs) (total xs) a
      (NativeCappedSweep.sweep (NativeColdForce.step slots leaders gaps d f) d serve (xs.map (raw bands)) a) := by
  induction xs generalizing a with
  | nil =>
    have noCold : idle ([] : List (Piece M m))=NativeCappedEffects.None_ := funext fun i => propext (by simp [idle,NativeCappedEffects.None_])
    have noChild : total ([] : List (Piece M m))=NativeCappedEffects.None_ := funext fun i => propext (by simp [total,NativeCappedEffects.None_])
    rw [noCold,noChild]
    exact NativeCappedEffects.empty owns a
  | cons p xs ih =>
    let mid := NativeCappedFrameState.step bands slots leaders gaps d f serve p a
    have done_ := piece bands slots leaders gaps d places f owns named pre serve end_ fresh resident p a (valid p List.mem_cons_self)
    obtain ⟨away,rest⟩ := List.pairwise_cons.mp apart
    have later := ih mid rest (fun q mem => NativeCappedSavedRoster.localPre owns pre local_ q (valid q (List.mem_cons_of_mem p mem))
      (fun i h => by
        have ext : ¬area p i := fun hit => away q mem i hit h
        have cold : ¬coldArea p i := fun hit => ext (NativeCappedFinalRoster.included p i hit)
        exact ⟨(done_.marks i).trans (NativeCappedEffects.no cold _),
          fun x owns_ => (done_.leaves i x owns_).trans (NativeCappedEffects.no ext _)⟩))
    have all := NativeCappedEffects.join owns done_ later (out:=idle (p::xs)) (done_:=total (p::xs))
      (fun i => by simp [idle]) (fun i => by simp [total])
    cases p <;> exact all

theorem frame (xs : List (Piece M m)) (bits : Vector Bool (m+1)) (s : State A T g h)
    (old : Valid owns pre xs (⟨s,bits,[],0,0,0,0⟩ : Acc A T g h m M)) :
    let out := NativeCappedSweep.frame (NativeColdForce.step slots leaders gaps d f) d serve (xs.map (raw bands)) bits s
    out.2=[] ∧ ∀i x,owns i x → out.1.state.store.machine.finished x=true := by
  intro out
  let a : Acc A T g h m M := ⟨s,bits,[],0,0,0,0⟩
  have separate := NativeCappedSavedRoster.exclusive xs (fun i => NativeCappedSavedRoster.length _ (old i))
  have done_ := sweep bands slots leaders gaps d places f owns named pre local_ serve end_ fresh resident xs a separate (NativeCappedSavedRoster.one old)
  have closed : out.1.reverse=[] := done_.records
  refine ⟨congrArg List.reverse closed,?_⟩
  intro i x belongs
  have eq := done_.leaves i x belongs
  by_cases inList : total xs i
  · exact eq.trans (NativeCappedEffects.yes inList _)
  · have absent := old i
    rw [NativeCappedSavedRoster.absent xs i inList] at absent
    exact eq.trans ((NativeCappedEffects.no inList _).trans (absent.2 x belongs))

end UndirectedSSSP.NativeCappedCloseState
