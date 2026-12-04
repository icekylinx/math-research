import NativeCappedOfferBook

/-! Every administrative split can only decrease raw keys. This
includes the ordinary query before a forced split, its two physical
cuts, and every actual neighbor offer. The serial book and its callback
samples are unchanged throughout that administrative work. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedKeyDrops

open scoped NNReal
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles Store)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdIntervals (Range)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure Drops (s t : State A T g h) : Prop where
  book : t.store.machine.body=s.store.machine.body
  samples : t.samples=s.samples
  reached : t.store.machine.reached=s.store.machine.reached
  keys : ∀a,t.store.machine.key a≤s.store.machine.key a

theorem self (s : State A T g h) : Drops s s := ⟨rfl,rfl,rfl,fun _ => le_rfl⟩
theorem Drops.then {s t u : State A T g h} (left : Drops s t) (right : Drops t u) : Drops s u :=
  ⟨right.book.trans left.book,right.samples.trans left.samples,right.reached.trans left.reached,fun a => (right.keys a).trans (left.keys a)⟩

variable [DecidableEq A] (slots : Handles A h)

theorem applyOffers (state : Store A B h) (os : List (WindowExhaustion.Offer A)) :
    (os.foldl (NativeColdOffers.deliver slots) state).machine=os.foldl WindowExhaustion.update state.machine := by
  induction os generalizing state with
  | nil => rfl
  | cons o os ih => rw [List.foldl,List.foldl,ih,NativeColdOffers.machine]

theorem callback (loc : NativePhysicalCalendar.Addressing A T g) [DecidableEq T] {point : T → V}
    (rows : PhysicalBusiness.GraphRows G point) (leaf : MarkTree.Site g) (a : A) (cuts : MarkTree.Site g → NativeCuts.Cut ℝ)
    (z : ProxyCalendar.Fire) (s : State A T g h) :
    physical (NativeColdPhysical.callback slots loc rows leaf a cuts z s)=NativePhysicalCalendar.act loc rows leaf a cuts z (physical s) := by
  let work := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) a z.key s.store.machine.body
  let warm := {s.store with machine:={s.store.machine with body:=work.1,finished:=fun b => b==a || s.store.machine.finished b}}
  exact congrArg (fun m => NativePhysicalCalendar.State.mk m (NativeColdPhysical.callback slots loc rows leaf a cuts z s).samples)
    (applyOffers slots warm work.2)

omit [DecidableEq A] in
private theorem isolated (s : Store A B h) (r : Range h) : (NativeColdIntervals.isolate s r).machine=s.machine := by
  cases next : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,next,NativeColdOffers.partition]

variable (c : Children G pts m) (d : Directory h m) (f : Frame w)

theorem opened (tags : Vector Bool (m+1)) (s : State A T g h) (p : Pivot A h m) :
    Drops s (NativeColdPivot.openChild slots c d f tags s p).physical := by
  let part := NativeColdIntervals.isolate s.store (d.bounds.get p.index)
  let os := NativeColdPhysical.messages c f tags p.index p.key
  have same : (os.foldl (NativeColdOffers.deliver slots) part).machine=os.foldl WindowExhaustion.update s.store.machine :=
    (applyOffers slots part os).trans (congrArg (os.foldl WindowExhaustion.update) (isolated _ _))
  have facts := NativeCappedOfferBook.delivered s.store.machine os
  exact ⟨(congrArg (·.body) same).trans (ClosedPhysicalRoot.delivered os s.store.machine).1,rfl,
    (congrArg (·.reached) same).trans facts.1,fun a => (congrArg (fun z => z.key a) same).le.trans (facts.2.1 a)⟩

theorem normal (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) :
    Drops s (NativeColdPivot.step slots c d f r tags s).physical := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let paid := {s with store:={s.store with work:=s.store.work+got.work+8}}
  cases choice : NativeColdPivot.pick slots d f r tags s got.state with
  | none =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from choice]
    exact ⟨rfl,rfl,rfl,fun _ => le_rfl⟩
  | some p =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some p from choice]
    exact (show Drops s paid from ⟨rfl,rfl,rfl,fun _ => le_rfl⟩).then (opened slots c d f tags paid p)

theorem step (leaders : Array (Index h)) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) :
    Drops s (NativeColdForce.step slots leaders c d f r tags s).physical := by
  let first := NativeColdPivot.step slots c d f r tags s
  have bounds := normal slots c d f r tags s
  have paid (v : State A T g h) (n : Nat) : Drops v (NativeColdProgram.fee v n) := ⟨rfl,rfl,rfl,fun _ => le_rfl⟩
  cases selected : first.pivot with
  | some p =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=some p from selected]
    exact bounds.then (paid _ _)
  | none =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from selected]
    split
    · cases NativeColdForce.next slots leaders d f r tags s with
      | none => exact (bounds.then (paid _ _)).then (paid _ _)
      | some p => exact ((bounds.then (paid _ _)).then (paid _ _)).then (opened slots c d f tags _ p)
    · exact bounds.then (paid _ _)

end UndirectedSSSP.NativeCappedKeyDrops
