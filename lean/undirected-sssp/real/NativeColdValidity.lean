import NativeColdArchive

/-! The complete sparse recursive program preserves both its exact
current-price index and its actual physical callback ledger on every
execution, including missed probes, charged administrative neighbor
updates, clipped child cursors, and partially retained hot lists. -/

noncomputable section
namespace UndirectedSSSP.NativeColdValidity

open scoped NNReal
open NativeColdOffers (Handles Store Synced)
open NativeColdPhysical (State physical)
open NativeColdIntervals (Range)
open NativeColdProgram (Program Saved Window)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeColdOrder (Service)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeSplitInvariant (Correct)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows Sound)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V}
variable {points : Anchors A V} (slots : Handles A h) (loc : Addressing A T g) (rows : GraphRows G point)
variable (src : V) (base : Nat)

structure Live (s : State A T g h) : Prop where
  prices : Synced slots s.store
  partition : ∃cuts,Correct 3 h s.store.bank cuts
  archive : NativeColdArchive.Law loc rows src base (physical s)

omit [DecidableEq A] in
theorem mount (book : ClosedPhysicalRoot.Book A T) (force : A → ℝ) (lo : ℝ) (sound : Sound G src point book.physical) :
    Live slots loc rows src book.next (NativeColdPhysical.mount slots (NativePhysicalCalendar.initial book force lo)) := by
  have bound := NativeColdPhysical.first slots (NativePhysicalCalendar.initial (tree:=g) book force lo)
  exact ⟨bound.2.1,⟨_,bound.2.2⟩,NativeColdArchive.initial loc rows src book force lo sound⟩

omit [DecidableEq A] in
theorem charged (s : State A T g h) (n : Nat) (ok : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeColdProgram.fee s n) := ⟨ok.prices,ok.partition,ok.archive⟩

omit [DecidableEq A] in
private theorem isolated (s : Store A B h) (r : Range h) :
    (NativeColdIntervals.isolate s r).machine=s.machine := by
  cases read : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,read,NativeColdOffers.partition]

theorem pivot (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w) :
    NativeColdPreserve.Pivots slots c d f (Live slots loc rows src base) := by
  intro r tags s old
  obtain ⟨cuts,ok⟩ := old.partition
  let out := NativeColdPivot.step slots c d f r tags s
  have good := NativeColdPivot.formed slots c d f r tags s old.prices ok
  refine ⟨good.1,⟨_,good.2⟩,?_⟩
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let tested := {s with store:={s.store with work:=s.store.work+got.work+8}}
  cases answer : NativeColdPivot.pick slots d f r tags s got.state with
  | none =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s
      (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from answer]
    exact old.archive
  | some p =>
    let cut := NativeColdIntervals.isolate tested.store (d.bounds.get p.index)
    let state := {tested with store:=cut}
    let os := NativeColdPhysical.messages c f tags p.index p.key
    let result := NativeColdPhysical.release slots c f tags p.index p.key state
    have prev : state.store.machine=s.store.machine := isolated tested.store (d.bounds.get p.index)
    obtain ⟨saved,aligned⟩ := NativeColdIntervals.actual (s:=tested.store) old.prices ok (d.bounds.get p.index)
    have moved := (NativeColdPhysical.registered slots c f tags p.index p.key state saved aligned).1
    have book : result.store.machine.body=s.store.machine.body := by
      change (NativeColdPhysical.release ..).store.machine.body=_
      rw [moved];exact (ClosedPhysicalRoot.delivered os state.store.machine).1.trans (congrArg (·.body) prev)
    have finished : result.store.machine.finished=s.store.machine.finished := by
      change (NativeColdPhysical.release ..).store.machine.finished=_
      rw [moved];exact (ClosedPhysicalRoot.delivered os state.store.machine).2.trans (congrArg (·.finished) prev)
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s
      (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some p from answer,NativeColdPivot.openChild]
    change NativeColdArchive.Archive loc rows src base result.store.machine.body s.samples result.store.machine.finished
    rw [book,finished];exact old.archive

theorem leaf (x : Site g) (lo : ℝ) (hi : Cut ℝ) (cuts : Site g → Cut ℝ) (s : State A T g h)
    (old : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeColdTerminal.visit slots loc rows x lo hi cuts s).1 := by
  classical
  unfold NativeColdTerminal.visit
  cases assigned : loc.handle x with
  | none => exact old
  | some a =>
    cases done_ : s.store.machine.finished a with
    | true =>
      have none_ : (NativePhysicalCalendar.leafAction loc rows x a cuts).pending (physical s)=none := by
        simp [NativePhysicalCalendar.leafAction,physical,done_]
      simp only [none_];exact old
    | false =>
      let q := ClosedPhysicalRoot.event loc.ports a (s.store.machine.key a) s.store.machine.body.next
      have pending : (NativePhysicalCalendar.leafAction loc rows x a cuts).pending (physical s)=some q := by
        simp [NativePhysicalCalendar.leafAction,physical,done_,q]
      simp only [pending];split
      · let fire := {q with serial:=s.store.machine.body.next}
        obtain ⟨mask,bound⟩ := old.partition
        have same := NativeColdPhysical.executed slots loc rows x a cuts fire s old.prices bound
        refine ⟨same.2.1,⟨mask,same.2.2.1⟩,?_⟩
        rw [same.1]
        exact NativeColdArchive.acted loc rows src base x a assigned cuts fire (physical s) old.archive done_
      · exact old

theorem terminal (p : NativeColdProgram.Terminal t) (win : Window) (path : Path g t) (s : State A T g h)
    (old : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeColdProgram.terminal slots loc rows p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf b => exact leaf slots loc rows src base _ _ _ _ _ (charged slots loc rows src base s 1 old)

theorem run (k : Nat) {t} (p : Program G points h k t) (win : Window) (path : Path g t)
    (mem : Saved k p) (s : State A T g h) (old : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeColdProgram.run slots loc rows k p win path mem s).1 := by
  induction k generalizing t win s with
  | zero => exact terminal slots loc rows src base p win path s old
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots loc rows src base p win path s old
    | inr group =>
      rw [NativeColdProgram.run]
      apply NativeColdPreserve.frames
      · exact fun f => pivot slots loc rows src base group.gaps group.directory f
      · intro f i resident live valid
        exact ih _ _ _ _ _ valid
      · exact charged slots loc rows src base
      · exact charged slots loc rows src base s _ old

theorem begun (p : Program G points h k g) (book : ClosedPhysicalRoot.Book A T) (force : A → ℝ) (lo : ℝ)
    (hi : Cut ℝ) (sound : Sound G src point book.physical) :
    Live slots loc rows src book.next
      (NativeColdProgram.begin slots loc rows p lo hi (NativeColdPhysical.mount slots (NativePhysicalCalendar.initial book force lo))).1 :=
  run slots loc rows src book.next _ _ _ _ _ _ (mount slots loc rows src book force lo sound)

end UndirectedSSSP.NativeColdValidity
