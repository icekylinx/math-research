import NativeCappedBands

/-! An actual normal or forced pivot can change just one previously
clear child bit. The neighbor messages never retire physical leaves.
These facts hold before imposing geometric correctness of a query. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedMarks

open scoped NNReal
open NativeColdIntervals (Range)
open NativeColdOffers (Handles Store)
open NativeColdPhysical (State)
open NativeColdPivot (Directory Pivot Result)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h)

theorem delivered {B : Type} (s : Store A B h) (offers : List (WindowExhaustion.Offer A)) :
    (offers.foldl (NativeColdOffers.deliver slots) s).machine.finished=s.machine.finished := by
  induction offers generalizing s with
  | nil => rfl
  | cons o tail ih =>
    rw [List.foldl,ih,NativeColdOffers.machine];rfl

omit [DecidableEq A] in
private theorem isolated (s : Store A B h) (r : Range h) : (NativeColdIntervals.isolate s r).machine=s.machine := by
  cases after_ : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,after_,NativeColdOffers.partition]

theorem opened (c : Children G pts m) (d : Directory h m) (f : Frame w) (tags : Vector Bool (m+1)) (s : State A T g h)
    (p : Pivot A h m) : (NativeColdPivot.openChild slots c d f tags s p).physical.store.machine.finished=s.store.machine.finished := by
  let split := NativeColdIntervals.isolate s.store (d.bounds.get p.index)
  exact (delivered slots split (NativeColdPhysical.messages c f tags p.index p.key)).trans
    (congrArg (·.finished) (isolated s.store (d.bounds.get p.index)))

def Flags (tags : Vector Bool (m+1)) (out : Result A T g h m) :=
  match out.pivot with
  | none => out.opened=tags
  | some p => tags.get p.index=false ∧ out.opened=NativeGapRelease.mark tags p.index

variable (c : Children G pts m) (d : Directory h m) (f : Frame w)

theorem normal (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) :
    let out := NativeColdPivot.step slots c d f r tags s
    out.physical.store.machine.finished=s.store.machine.finished ∧ Flags tags out := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let counted := {s with store:={s.store with work:=s.store.work+got.work+8}}
  cases choice : NativeColdPivot.pick slots d f r tags s got.state with
  | none =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from choice]
    exact ⟨trivial,rfl⟩
  | some p =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some p from choice]
    exact ⟨opened slots c d f tags counted p,(NativeColdPivot.found slots d f r tags s got.state choice).2.2.2.2.2.2.1,rfl⟩

theorem actual (leaders : Array (Index h)) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) :
    let out := NativeColdForce.step slots leaders c d f r tags s
    out.physical.store.machine.finished=s.store.machine.finished ∧ Flags tags out := by
  let first := NativeColdPivot.step slots c d f r tags s
  have checked := normal slots c d f r tags s
  cases hit : first.pivot with
  | some p =>
    have bits := checked.2
    change Flags tags first at bits
    simp only [Flags,hit] at bits
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=some p from hit]
    exact ⟨checked.1,by simpa only [Flags,show (NativeColdPivot.step slots c d f r tags s).pivot=some p from hit] using bits⟩
  | none =>
    have bits := checked.2
    change Flags tags first at bits
    simp only [Flags,hit] at bits
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from hit]
    split
    · cases force : NativeColdForce.next slots leaders d f r tags s with
      | none =>
        exact ⟨checked.1,by simpa only [Flags,show (NativeColdPivot.step slots c d f r tags s).pivot=none from hit] using bits⟩
      | some p =>
        let test := NativeColdProgram.fee (NativeColdProgram.fee first.physical 1) 8
        exact ⟨(opened slots c d f tags test p).trans checked.1,(NativeColdForce.offered slots leaders d f r tags s force).2.2.2.2.1,rfl⟩
    · exact ⟨checked.1,by simpa only [Flags,show (NativeColdPivot.step slots c d f r tags s).pivot=none from hit] using bits⟩

theorem admitted (leaders : Array (Index h)) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h)
    {p : Pivot A h m} (yes : (NativeColdForce.step slots leaders c d f r tags s).pivot=some p) : f.slice.Contains p.key := by
  rw [NativeColdForce.chosen] at yes
  cases result : (NativeColdPivot.step slots c d f r tags s).pivot with
  | some q =>
    have eq : q=p := Option.some.inj (by simpa [result] using yes)
    rw [NativeColdOrder.selected] at result
    exact eq ▸ (NativeColdPivot.found slots d f r tags s _ result).2.2.2.1
  | none =>
    cases last : NativeColdForce.finalCell f with
    | false => simp [result,last] at yes
    | true =>
      have chosen : NativeColdForce.next slots leaders d f r tags s=some p := by simpa [result,last] using yes
      rw [(NativeColdForce.offered slots leaders d f r tags s chosen).1]
      simpa [NativeColdForce.finalCell] using last

theorem get (tags : Vector Bool (m+1)) (i x : Fin (m+1)) : (NativeGapRelease.mark tags i).get x=if x=i then true else tags.get x := by
  by_cases same : x=i
  · subst x;exact (Vector.getElem_set_self i.isLt).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right same]
    exact Vector.getElem_set_ne i.isLt x.isLt (fun eq => same (Fin.ext eq.symm))

end UndirectedSSSP.NativeCappedMarks
