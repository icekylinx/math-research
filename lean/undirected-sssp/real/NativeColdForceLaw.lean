import NativeColdObservation

/-! A final range split preserves the actual physical book and the shared
blocked index. Its work is constant after charging the drop in the
register potential. At the permanent cap, the first real child of a
correct saved range is opened even when its minimum has a later price. -/

noncomputable section
namespace UndirectedSSSP.NativeColdForceLaw

open scoped NNReal
open NativeColdProgram (fee)
open NativeColdOffers (Handles Store)
open NativeColdPhysical (State)
open NativeColdValidity (Live)
open NativeColdIntervals (Range Includes Within)
open NativeColdPivot (Directory Pivot)
open NativeSplitBlocks (Index)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}

omit [DecidableEq A] in
private theorem isolated (s : Store A B h) (r : Range h) :
    (NativeColdIntervals.isolate s r).machine=s.machine := by
  cases read : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,read,NativeColdOffers.partition]

theorem opened (slots : Handles A h) (loc : Addressing A T full) (rows : GraphRows G point) (src : V) (base : Nat)
    (c : Children G pts m) (d : Directory h m) {w : ℝ} (f : Frame w) (tags : Vector Bool (m+1))
    (s : State A T full h) (choice : Pivot A h m) (old : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeColdPivot.openChild slots c d f tags s choice).physical := by
  obtain ⟨cuts,ok⟩ := old.partition
  let part := NativeColdIntervals.isolate s.store (d.bounds.get choice.index)
  let state := {s with store:=part}
  let out := NativeColdPhysical.release slots c f tags choice.index choice.key state
  let os := NativeColdPhysical.messages c f tags choice.index choice.key
  obtain ⟨prices,valid⟩ := NativeColdIntervals.actual old.prices ok (d.bounds.get choice.index)
  obtain ⟨moved,remains,bound,_⟩ := NativeColdPhysical.registered slots c f tags choice.index choice.key state prices valid
  have prev : state.store.machine=s.store.machine := isolated s.store (d.bounds.get choice.index)
  have book : out.store.machine.body=s.store.machine.body :=
    (congrArg (·.body) moved).trans ((ClosedPhysicalRoot.delivered os state.store.machine).1.trans (congrArg (·.body) prev))
  have marked : out.store.machine.finished=s.store.machine.finished :=
    (congrArg (·.finished) moved).trans ((ClosedPhysicalRoot.delivered os state.store.machine).2.trans (congrArg (·.finished) prev))
  refine ⟨remains,⟨_,bound⟩,?_⟩
  change NativeColdArchive.Archive loc rows src base out.store.machine.body s.samples out.store.machine.finished
  rw [book,marked];exact old.archive

theorem measured (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full)
    (rows : GraphRows G point) (src : V) (base : Nat) (c : Children G pts m) (d : Directory h m) {w : ℝ}
    (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T full h) (old : Live slots loc rows src base s) :
    Live slots loc rows src base (NativeColdForce.step slots leaders c d f r tags s).physical := by
  let first := NativeColdPivot.step slots c d f r tags s
  have ok := NativeColdValidity.pivot slots loc rows src base c d f r tags s old
  have normal := NativeColdValidity.charged slots loc rows src base first.physical 1 ok
  cases n : first.pivot with
  | some p =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=some p from n]
    exact normal
  | none =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from n]
    cases atEnd : NativeColdForce.finalCell f with
    | false => exact normal
    | true =>
      simp only [↓reduceIte]
      have paid := NativeColdValidity.charged slots loc rows src base _ 8 normal
      cases fst : NativeColdForce.next slots leaders d f r tags s with
      | none => exact paid
      | some p => exact opened slots loc rows src base c d f tags _ p paid

omit [DecidableEq T] in
theorem responds (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m)
    {w : ℝ} (f : Frame w) (atEnd : NativeColdForce.finalCell f=true) (r : Range h) (tags : Vector Bool (m+1))
    (s : State A T full h) (a : A) (i : Fin (m+1)) :
    let x := NativeColdForce.head (d.bounds.get 0).first (leaders[d.sentinel]?.getD r.first) r
    slots.names.get x=some a → NativeColdPivot.child d x=some i → s.store.machine.finished a=false →
    tags.get i=false → Within r (d.bounds.get i) → (NativeColdForce.step slots leaders c d f r tags s).pivot.isSome := by
  intro x real target fresh free part
  have inside : NativeColdPivot.inside r (d.bounds.get i)=true := decide_eq_true part
  have first : NativeColdForce.next slots leaders d f r tags s=some ⟨i,x,a,f.cap⟩ := by
    change (do
      let b ← slots.names.get x
      let j ← NativeColdPivot.child d x
      if s.store.machine.finished b || tags.get j || !(NativeColdPivot.inside r (d.bounds.get j)) then none
      else some (⟨j,x,b,f.cap⟩ : Pivot A h m))=_
    simp [real,target,fresh,free,inside]
  rw [NativeColdForce.chosen]
  cases (NativeColdPivot.step slots c d f r tags s).pivot <;> simp [atEnd,first]

omit [DecidableEq T] in
theorem paid (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m) {w : ℝ}
    (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T full h) (mask : Index h → Prop)
    (sync : NativeColdOffers.Synced slots s.store) (valid : NativeSplitInvariant.Correct 3 h s.store.bank mask) :
    let out := (NativeColdForce.step slots leaders c d f r tags s).physical
    out.store.work+NativeSplitBankLedger.credit 3 h out.store.bank≤s.store.work+NativeSplitBankLedger.credit 3 h s.store.bank+168 := by
  let first := NativeColdPivot.step slots c d f r tags s
  let amount := fun p : State A T full h => p.store.work+NativeSplitBankLedger.credit 3 h p.store.bank
  have fee_add (p : State A T full h) (n : Nat) : amount (fee p n)=amount p+n := by
    change p.store.work+n+NativeSplitBankLedger.credit 3 h p.store.bank=p.store.work+NativeSplitBankLedger.credit 3 h p.store.bank+n
    omega
  have one : amount first.physical≤amount s+123 := NativeColdSpend.step slots c d f r tags s sync valid
  have ok := NativeColdPivot.formed slots c d f r tags s sync valid
  let next := fee first.physical 1
  let tested := fee next 8
  have left : amount next=amount first.physical+1 := fee_add _ _
  have right : amount tested=amount next+8 := fee_add _ _
  change amount (NativeColdForce.step slots leaders c d f r tags s).physical≤amount s+168
  cases n : first.pivot with
  | some p =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=some p from n]
    change amount next≤_;omega
  | none =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from n]
    cases atEnd : NativeColdForce.finalCell f with
    | false => change amount next≤_;omega
    | true =>
      simp only [↓reduceIte]
      cases fnd : NativeColdForce.next slots leaders d f r tags s with
      | none => change amount tested≤_;omega
      | some p =>
        have estimate := NativeColdSpend.opened slots c d f tags tested p ok.1 ok.2
        change amount (NativeColdPivot.openChild slots c d f tags tested p).physical≤amount tested+36 at estimate
        change amount (NativeColdPivot.openChild slots c d f tags tested p).physical≤amount s+168
        omega

end UndirectedSSSP.NativeColdForceLaw
