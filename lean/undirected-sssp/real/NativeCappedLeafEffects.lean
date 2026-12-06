import NativeCappedClosure

/-! The terminal transition both retires its named observation and preserves
every other retirement flag. These statements hold directly on the book,
including unsynchronized stores. Recursive visits also preserve any
retirement outside their descendants and all earlier retirements. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedLeafEffects

open scoped NNReal
open NativeColdProgram (Program Terminal Window Saved fee Loop)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativePhysicalCalendar (Addressing)
open NativeClockPhysical (Path)
open NativeClockMachine (Parent Frame)
open NativeColdTerminal (Route)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeColdOrder (Service)
open NativeCuts (Cut)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V}
variable (slots : Handles A h) (loc : Addressing A T g) (rows : GraphRows G point)

theorem callback (x : Site g) (a : A) (cuts : Site g → Cut ℝ) (f : ProxyCalendar.Fire) (s : State A T g h) :
    (NativeColdPhysical.callback slots loc rows x a cuts f s).store.machine.finished=
      (fun b => b==a || s.store.machine.finished b) := NativeCappedMarks.delivered slots _ _

theorem observation (x : Site g) (p : Parent tag) (cuts : Site g → Cut ℝ) (s : State A T g h) :
    let answer := NativeColdObservation.visit slots loc rows x p cuts s
    ∀b,answer.1.store.machine.finished b=
      (s.store.machine.finished b || (loc.handle x==some b && answer.2.isNone)) := by
  intro out b
  dsimp only [out]
  unfold NativeColdObservation.visit
  cases named : loc.handle x with
  | none => simp
  | some a =>
    dsimp only
    cases was : s.store.machine.finished a with
    | true =>
      by_cases same : b=a
      · subst b;simp [was]
      · simp [Ne.symm same]
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      cases picked : NativeColdObservation.selected p (s.store.machine.key a) with
      | none => simp
      | some z =>
        dsimp only
        rw [callback]
        by_cases same : b=a
        · subst b;simp
        · simp [show (b==a)=false from Bool.eq_false_iff.mpr (fun e => same (eq_of_beq e)),
                show (a==b)=false from Bool.eq_false_iff.mpr (fun e => same (eq_of_beq e).symm)]

theorem forced (x : Site g) (p : Parent tag) (end_ : (NativeColdObservation.limit p).isSome)
    (cuts : Site g → Cut ℝ) (s : State A T g h) :
    let out := NativeColdObservation.visit slots loc rows x p cuts s
    out.2=none ∧ ∀b,out.1.store.machine.finished b=(s.store.machine.finished b || loc.handle x==some b) := by
  intro out
  obtain ⟨cap,atCap⟩ := Option.isSome_iff_exists.mp end_
  have ends : out.2=none := by
    dsimp only [out,NativeColdObservation.visit]
    cases name : loc.handle x with
    | none => rfl
    | some a =>
      obtain ⟨z,picked,_,_⟩ := NativeColdObservation.forced p atCap (s.store.machine.key a)
      dsimp only
      split
      · rfl
      · rw [picked]
  refine ⟨ends,fun b => ?_⟩
  have marked := observation slots loc rows x p cuts s b
  change out.1.store.machine.finished b=_ at marked
  simpa only [show (NativeColdObservation.visit slots loc rows x p cuts s).2=none from ends,
    Option.isNone_none,Bool.and_true] using marked

theorem descend (f : Frame w) (r : Route w t sub) (path : Path g t) (x : Site sub) :
    ∃y : Site t,(NativeColdTerminal.descend f r path).embed x=path.embed y := by
  induction r with
  | here => exact ⟨x,rfl⟩
  | left _ ih => exact ih path (Site.left x)
  | right _ ih => exact ih path (Site.right x)

variable (leaders : Array (Index h))
variable {pts : Anchors A V}

omit [DecidableEq T] in
private theorem frames (gaps : NativeGapRelease.Children G pts m) (d : NativeColdPivot.Directory h m)
    (visits : (f : Frame w) → Service A T g h m M) (fs : List (Frame w)) (b : A) (value : Bool)
    (law : ∀f∈fs, NativeColdPreserve.Visits (fun s => s.store.machine.finished b=value) (visits f))
    (s : Loop A T g h m M) (old : s.physical.store.machine.finished b=value) :
    (NativeCappedProgram.frames slots leaders gaps d visits fs s).physical.store.machine.finished b=value := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih (fun p mem => law p (List.mem_cons_of_mem f mem))
    apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (visits f)
      (fun v => v.store.machine.finished b=value) _ (law f List.mem_cons_self) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old
    intro r tags state good
    exact (congrFun (NativeCappedMarks.actual slots gaps d f leaders r tags state).1 b).trans good

theorem stable (k : Nat) {t} (code : Program G pts h k t) (win : Window) (path : Path g t) (cache : Saved k code)
    (s : State A T g h) (b : A) (value : Bool) (prior : s.store.machine.finished b=value)
    (outside : value=true ∨ ∀x : Site t,loc.handle (path.embed x)≠some b) :
    (NativeCappedProgram.run slots leaders loc rows k code win path cache s).1.store.machine.finished b=value := by
  have base {t} (p : Terminal t) (win : Window) (path : Path g t) (s : State A T g h)
      (prior : s.store.machine.finished b=value) (outside : value=true ∨ ∀x : Site t,loc.handle (path.embed x)≠some b) :
      (NativeCappedProgram.terminal slots loc rows p win path s).1.store.machine.finished b=value := by
    cases p with
    | quiet => exact prior
    | leaf flag =>
      apply (observation slots loc rows _ win.2 _ (fee s 1) b).trans
      change (s.store.machine.finished b || _)=value
      rw [prior]
      rcases outside with rfl|miss
      · rfl
      · simp [miss (.vertex flag)]
  induction k generalizing t win s with
  | zero => exact base code win path s prior outside
  | succ k ih =>
    cases code with
    | inl p => exact base p win path s prior outside
    | inr group =>
      rw [NativeCappedProgram.run]
      apply frames slots leaders
      · intro f _ i mem live was
        apply ih _ _ _ _ _ was
        exact outside.imp_right fun absent x => by
          obtain ⟨y,eq⟩ := descend f (group.route mem.1) path x
          rw [eq];exact absent y
      · exact prior

end UndirectedSSSP.NativeCappedLeafEffects
