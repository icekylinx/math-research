import NativeColdSpend

/-! Visit a parent's saved list in rank order. Opening an interior
pivot descends into its left residual before servicing the pivot, then
descends into the right residual using the physical state just produced.
Tail accumulation writes every surviving interval or hot child once. -/

noncomputable section
namespace UndirectedSSSP.NativeColdOrder

open scoped NNReal
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdIntervals (Range Within)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)

inductive Item (M : Type*) (h m : Nat) where
  | cold (range : Range h)
  | hot (child : Fin (m+1)) (memo : M)

structure Service (A T : Type*) (g : MarkTree.Tree ℝ) (h m : Nat) (M : Type*) where
  first : Pivot A h m → M
  visit : Fin (m+1) → M → State A T g h → State A T g h × Option M

structure Acc (A T : Type*) (g : MarkTree.Tree ℝ) (h m : Nat) (M : Type*) where
  state : State A T g h
  opened : Vector Bool (m+1)
  reverse : List (Item M h m) := []
  probes : Nat := 0
  starts : Nat := 0
  served : Nat := 0
  exhausted : Nat := 0

def hot (serve : Service A T g h m M) (i : Fin (m+1)) (memo : M) (s : Acc A T g h m M) : Acc A T g h m M :=
  let real := serve.visit i memo s.state
  let save := match real.2 with
    | none => s.reverse
    | some cache => .hot i cache::s.reverse
  {s with state:=real.1,reverse:=save,served:=s.served+1}

variable [DecidableEq A]
variable {G : Graph V ℝ≥0 I} {points : Anchors A V}
variable (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
variable (serve : Service A T g h m M)

theorem selected (r : Range h) (opened : Vector Bool (m+1)) (s : State A T g h) :
    (NativeColdPivot.step slots c d f r opened s).pivot=
      NativeColdPivot.pick slots d f r opened s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state := by
  simp only [NativeColdPivot.step];split <;> (rename_i h;exact h.symm)

theorem target (r : Range h) (opened : Vector Bool (m+1)) (s : State A T g h) {p : Pivot A h m}
    (chosen : (NativeColdPivot.step slots c d f r opened s).pivot=some p) :
    Within r (d.bounds.get p.index) := by
  rw [selected] at chosen
  exact (NativeColdPivot.found slots d f r opened s _ chosen).2.2.2.2.2.2.2

def scan : Nat → Range h → Acc A T g h m M → Acc A T g h m M
  | 0,r,s => {s with reverse:=.cold r::s.reverse,exhausted:=s.exhausted+1}
  | fuel+1,r,s =>
    let step := NativeColdPivot.step slots c d f r s.opened s.state
    let next := {s with state:=step.physical,opened:=step.opened,probes:=s.probes+1}
    match step.pivot with
    | none => {next with reverse:=.cold r::s.reverse}
    | some p =>
      let child := d.bounds.get p.index
      let opened := {next with starts:=s.starts+1}
      let left := if before : r.first.val<child.first.val then scan fuel (NativeColdIntervals.left r child before) opened else opened
      let middle := hot serve p.index (serve.first p) left
      if after_ : child.last.val<r.last.val then scan fuel (NativeColdIntervals.right r child after_) middle else middle

def length (r : Range h) := r.last.val-r.first.val+1

def sweep : List (Item M h m) → Acc A T g h m M → Acc A T g h m M
  | [],s => s
  | .cold r::xs,s => sweep xs (scan slots c d f serve (length r) r s)
  | .hot i cache::xs,s => sweep xs (hot serve i cache s)

def frame (items : List (Item M h m)) (tags : Vector Bool (m+1)) (s : State A T g h) :
    Acc A T g h m M × List (Item M h m) :=
  let finished := sweep slots c d f serve items ⟨s,tags,[],0,0,0,0⟩
  (finished,finished.reverse.reverse)

theorem excludes (r child : Range h) (sub : Within r child) :
    (∀p : r.first.val<child.first.val,length (NativeColdIntervals.left r child p)<length r) ∧
    (∀p : child.last.val<r.last.val,length (NativeColdIntervals.right r child p)<length r) := by
  have ordered := child.ordered
  have lo := sub.1;have hi := sub.2
  constructor
  · intro p;change child.first.val-1-r.first.val+1<r.last.val-r.first.val+1;omega
  · intro p;change r.last.val-(child.last.val+1)+1<r.last.val-r.first.val+1;omega

theorem finishes (fuel : Nat) (r : Range h) (s : Acc A T g h m M) (enough : length r≤fuel) :
    (scan slots c d f serve fuel r s).exhausted=s.exhausted := by
  induction fuel generalizing r s with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := NativeColdPivot.step slots c d f r s.opened s.state
    cases chosen : out.pivot with
    | none =>
      simp only [scan,show (NativeColdPivot.step slots c d f r s.opened s.state).pivot=none from chosen]
    | some p =>
      let child := d.bounds.get p.index
      let next := {s with state:=out.physical,opened:=out.opened,probes:=s.probes+1,starts:=s.starts+1}
      have within_ := target slots c d f r s.opened s.state ((show out.pivot=some p from chosen))
      have small := excludes r child within_
      let left := if before : r.first.val<child.first.val then scan slots c d f serve fuel (NativeColdIntervals.left r child before) next else next
      let middle := hot serve p.index (serve.first p) left
      have first : left.exhausted=s.exhausted := by
        dsimp only [left];split
        · rename_i before;apply (ih _ _ (by have := small.1 before;omega)).trans;rfl
        · rfl
      simp only [scan,show (NativeColdPivot.step slots c d f r s.opened s.state).pivot=some p from chosen]
      split
      · rename_i after_
        exact (ih (NativeColdIntervals.right r child after_) middle (by have := small.2 after_;omega)).trans first
      · exact first

theorem complete (items : List (Item M h m)) (s : Acc A T g h m M) :
    (sweep slots c d f serve items s).exhausted=s.exhausted := by
  induction items generalizing s with
  | nil => rfl
  | cons item tail ih => cases item with
    | cold r => exact (ih _).trans (finishes slots c d f serve (length r) r s le_rfl)
    | hot i cache => exact ih (hot serve i cache s)

end UndirectedSSSP.NativeColdOrder
