import NativeColdAdmission
import NativeColdValidity

/-! Permanent-cap handling for the physical range scheduler. A normal
attained pivot keeps its place. Only an otherwise missed range in the
cell containing the permanent cap is opened at its first real child.
This occupies the child's proper position in the same left-to-right
sweep. No metric edge or physical walk is manufactured by forcing. -/

noncomputable section
namespace UndirectedSSSP.NativeColdForce

open scoped NNReal
open NativeColdIntervals (Range Within)
open NativeColdPivot (Directory Pivot Result)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdProgram (fee)
open NativeSplitBlocks (Index)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def finalCell {w : ℝ} (f : Frame w) : Bool := by classical exact decide (f.slice.Contains f.cap)

/-- Only the very first child can start with silent padding. All later
range starts are the next real child's cached original first leaf. -/
def head (initial actual : Index h) (r : Range h) : Index h := if r.first=initial then actual else r.first

theorem boundary {r : Range h} (kids : NativeColdBands.Children r m) (i j : Fin (m+1)) (ordered : i.val≤j.val) :
    head r.first (kids.first.get 0) (kids.span i j ordered)=kids.first.get i := by
  by_cases first : i.val=0
  · have eq : i=0 := Fin.ext first
    subst i
    simp [head,NativeColdBands.Children.span,NativeColdBands.Children.row,NativeColdBands.Children.lower]
  · have less : (kids.first.get 0).val<(kids.first.get i).val := kids.ordered (Nat.pos_of_ne_zero first)
    have low := (kids.inside 0).1
    have distinct : kids.first.get i≠r.first := fun eq => by rw [eq] at less;omega
    simp [head,NativeColdBands.Children.span,NativeColdBands.Children.row,NativeColdBands.Children.lower,first,distinct]

def next (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m) {w : ℝ} (f : Frame w)
    (r : Range h) (opened : Vector Bool (m+1)) (s : State A T g h) : Option (Pivot A h m) := do
  let i := head (d.bounds.get 0).first (leaders[d.sentinel]?.getD r.first) r
  let a ← slots.names.get i
  let j ← NativeColdPivot.child d i
  if s.store.machine.finished a || opened.get j || !(NativeColdPivot.inside r (d.bounds.get j)) then none
  else some ⟨j,i,a,f.cap⟩

theorem offered (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m) {w : ℝ} (f : Frame w)
    (r : Range h) (opened : Vector Bool (m+1)) (s : State A T g h) {p : Pivot A h m}
    (got : next slots leaders d f r opened s=some p) :
    p.key=f.cap ∧ slots.names.get p.leaf=some p.handle ∧ NativeColdPivot.child d p.leaf=some p.index ∧
      s.store.machine.finished p.handle=false ∧ opened.get p.index=false ∧ Within r (d.bounds.get p.index) := by
  let i := head (d.bounds.get 0).first (leaders[d.sentinel]?.getD r.first) r
  change (do
    let a ← slots.names.get i
    let j ← NativeColdPivot.child d i
    if s.store.machine.finished a || opened.get j || !(NativeColdPivot.inside r (d.bounds.get j)) then none
    else some (⟨j,i,a,f.cap⟩ : Pivot A h m))=some p at got
  cases a : slots.names.get i with
  | none => simp [a] at got
  | some who =>
    cases j : NativeColdPivot.child d i with
    | none => simp [a,j] at got
    | some child =>
      simp [a,j] at got
      obtain ⟨⟨⟨fresh,free⟩,inside⟩,rfl⟩ := got
      exact ⟨rfl,a,j,fresh,free,by simpa [NativeColdPivot.inside,Within] using inside⟩

variable [DecidableEq A] {G : Graph V ℝ≥0 I} {points : Anchors A V}

def step (slots : Handles A h) (leaders : Array (Index h)) (c : Children G points m) (d : Directory h m)
    {w : ℝ} (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) : Result A T g h m :=
  let first := NativeColdPivot.step slots c d f r tags s
  let paid := {first with physical:=fee first.physical 1}
  match first.pivot with
  | some _ => paid
  | none =>
    if finalCell f then
      let tested := {paid with physical:=fee paid.physical 8}
      match next slots leaders d f r tags s with
      | some p => NativeColdPivot.openChild slots c d f tags tested.physical p
      | none => tested
    else paid

theorem chosen (slots : Handles A h) (leaders : Array (Index h)) (c : Children G points m) (d : Directory h m)
    {w : ℝ} (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) :
    (step slots leaders c d f r tags s).pivot=
      (NativeColdPivot.step slots c d f r tags s).pivot.orElse
        (fun _ => if finalCell f then next slots leaders d f r tags s else none) := by
  cases first : (NativeColdPivot.step slots c d f r tags s).pivot with
  | some p => simp [step,first]
  | none =>
    cases final_ : finalCell f with
    | false => simp [step,first,final_]
    | true => cases n : next slots leaders d f r tags s <;> simp [step,first,final_,n,NativeColdPivot.openChild]

theorem position (slots : Handles A h) (leaders : Array (Index h)) (c : Children G points m) (d : Directory h m)
    {w : ℝ} (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h) {p : Pivot A h m}
    (yes : (step slots leaders c d f r tags s).pivot=some p) : Within r (d.bounds.get p.index) := by
  rw [chosen] at yes
  cases hit : (NativeColdPivot.step slots c d f r tags s).pivot with
  | some q =>
    have eq : q=p := Option.some.inj (by simpa [hit] using yes)
    exact eq ▸ NativeColdOrder.target slots c d f r tags s hit
  | none =>
    cases atEnd : finalCell f with
    | false => simp [hit,atEnd] at yes
    | true => exact (offered slots leaders d f r tags s (by simpa [hit,atEnd] using yes)).2.2.2.2.2

end UndirectedSSSP.NativeColdForce
