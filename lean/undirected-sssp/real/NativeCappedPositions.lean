import NativeCappedEvents

/-! Every reading in a capped physical root carries a cursor of its
actual original binary tree. Suppressing equal-unit wrappers retains all
their left and right cuts. Frames created by a resumed cursor enclose
the readings of their real descendants in the original root interval. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedPositions

open scoped NNReal
open NativeColdProgram (Program Terminal Saved Window Loop fee)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdOrder (Service)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame Parent)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open NativeSchedule (Reading Positioned lowerCut)
open NativeCuts (Cut)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}

def lift (path : Path full t) (r : Reading t) : Reading full := ⟨r.event,path.embed r.address,path.lift r.cut⟩

def Located (P : Reading full → Prop) (path : Path full t) (lo : ℝ) (hi : Cut ℝ) :=
  ∀r,Positioned lo hi r → P (lift path r)

def Logged (P : Reading full → Prop) (s : State A T full h) := ∀x∈s.samples,P x.reading

theorem route (P : Reading full → Prop) (f : Frame w) (r : NativeColdTerminal.Route w t sub) (path : Path full t)
    (valid : Located P path f.slice.lower f.slice.rightCut) :
    Located P (NativeColdTerminal.descend f r path) f.slice.lower f.slice.rightCut := by
  induction r with
  | here => exact valid
  | left prev ih => exact fun x fit => ih path valid _ (fit.liftLeft f.slice)
  | right prev ih => exact fun x fit => ih path valid _ (fit.liftRight f.slice)

theorem enclosed (P : Reading full → Prop) (p : Parent tag) (f : Frame w) (path : Path full t)
    (sub : p.lo≤f.slice.lower ∧ f.slice.rightCut.Included p.hi) (valid : Located P path p.lo p.hi) :
    Located P path f.slice.lower f.slice.rightCut := by
  intro x hit
  apply valid _ (hit.enclose _ sub.2)
  intro z before
  change ¬f.slice.lower≤z
  exact fun later => before (sub.1.trans later)

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h))

theorem unchanged (c : Children G pts m) (d : Directory h m) (f : Frame w) (r : Range h)
    (tags : Vector Bool (m+1)) (s : State A T full h) :
    (NativeColdForce.step slots leaders c d f r tags s).physical.samples=s.samples := by
  let first := NativeColdPivot.step slots c d f r tags s
  have regular : first.physical.samples=s.samples := by
    simp only [first,NativeColdPivot.step];split <;> rfl
  cases chosen : first.pivot with
  | some p =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=some p from chosen]
    exact regular
  | none =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from chosen]
    split
    · cases NativeColdForce.next slots leaders d f r tags s <;> exact regular
    · exact regular

theorem frames (P : Reading full → Prop) (c : Children G pts m) (d : Directory h m)
    (services : (f : Frame w) → Service A T full h m M) (fs : List (Frame w))
    (law : ∀f∈fs,NativeColdPreserve.Visits (Logged P) (services f)) (s : Loop A T full h m M) (old : Logged P s.physical) :
    Logged P (NativeCappedProgram.frames slots leaders c d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact old
  | cons f fs ih =>
    apply ih (fun q got => law q (List.mem_cons_of_mem _ got))
    apply NativeCappedSweep.preserved (NativeColdForce.step slots leaders c d f) d (services f) (Logged P) _ (law _ List.mem_cons_self)
      s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ old
    intro r tags state good x has
    exact good x ((unchanged slots leaders c d f r tags state) ▸ has)

variable [DecidableEq T] (loc : Addressing A T full) (rows : GraphRows G point)

theorem terminal (P : Reading full → Prop) (p : Terminal t) (win : Window) (path : Path full t)
    (placed : Located P path win.2.lo win.2.hi) (s : State A T full h) (old : Logged P s) :
    Logged P (NativeCappedProgram.terminal slots loc rows p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf b =>
    let x := path.embed (.vertex b)
    let body := fee s 1
    simp only [NativeCappedProgram.terminal,NativeColdObservation.visit]
    cases named : loc.handle (path.embed (.vertex b)) with
    | none => exact old
    | some a =>
      dsimp only
      cases spent : body.store.machine.finished a with
      | true => exact old
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        cases picked : NativeColdObservation.selected win.2 (body.store.machine.key a) with
        | none => exact old
        | some z =>
          let fire := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
          let read : Reading (.vertex b) := ⟨fire,.vertex b,fun _ => win.2.hi⟩
          have inside := NativeColdObservation.positioned win.2 _ picked
          have bounds := NativeSchedule.openBelow (win.2.hi.downward inside.1 inside.2)
          have valid : Positioned win.2.lo win.2.hi read := by
            refine ⟨inside,lowerCut win.2.lo,win.2.hi,.leaf b bounds,Cut.inc_refl _,Cut.inc_refl _,?_,inside.2,rfl⟩
            intro a;cases a;rfl
          intro sample has
          rcases List.mem_cons.mp has with rfl | later
          · exact placed read valid
          · exact old _ later

theorem run (P : Reading full → Prop) (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t)
    (placed : Located P path win.2.lo win.2.hi) (old : Saved k p) (s : State A T full h) (prior : Logged P s) :
    Logged P (NativeCappedProgram.run slots leaders loc rows k p win path old s).1 := by
  induction k generalizing t win s with
  | zero => exact terminal slots loc rows P p win path placed s prior
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots loc rows P p win path placed s prior
    | inr g =>
      let latest := NativeCappedProgram.refresh g.range old.cursor old.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
      have ordered := NativeClockMachine.ordered g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
      rw [NativeCappedProgram.run]
      apply frames slots leaders P
      · intro f occurs i resident live good
        apply ih _ _ _ _ _ _ good
        apply route
        have fit := ordered.inside f occurs
        exact enclosed P win.2 f path ⟨fit.1,fit.2.1⟩ placed
      · exact prior

theorem begun (p : Program G pts h k full) (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) (empty : s.samples=[]) :
    ∀x∈(NativeCappedProgram.begin slots leaders loc rows p lo hi s).1.samples,Positioned lo hi x.reading := by
  apply run slots leaders loc rows (Positioned lo hi) k p ⟨none,.root lo hi⟩ ⟨id,id⟩ (fun r ok => ok) (NativeColdProgram.fresh k p lo) s
  intro x has;rw [empty] at has;contradiction

end UndirectedSSSP.NativeCappedPositions
