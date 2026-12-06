import NativeColdOrder

/-! The sparse sweep charges its two possible residual probes to the
child it actually opens. A child can contribute this fee only once over
all parent frames, as witnessed by its own persistent opening bit. -/

noncomputable section
namespace UndirectedSSSP.NativeColdOrderCost

open scoped NNReal
open NativeColdOffers (Handles)
open NativeColdIntervals (Range)
open NativeColdPhysical (State)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdOrder (Acc Service Item scan sweep hot)
open OriginalOutput (Graph)
open NativeSplitService (free)
variable [DecidableEq A]
variable {G : Graph V ℝ≥0 I} {points : Anchors A V}
variable (slots : Handles A h) (c : Children G points m) (d : Directory h m) {w : ℝ} (f : Frame w)
variable (serve : Service A T g h m M)

def Balance (allowance : Nat) (s t : Acc A T g h m M) :=
  t.probes+2*s.starts≤s.probes+allowance+2*t.starts ∧
    t.starts+free t.opened=s.starts+free s.opened

omit [DecidableEq A] in
theorem idle (allowance : Nat) (s : Acc A T g h m M) : Balance allowance s s := ⟨by omega,rfl⟩

theorem now (r : Range h) (bits : Vector Bool (m+1)) (s : State A T g h) :
    let out := NativeColdPivot.step slots c d f r bits s
    match out.pivot with
    | none => out.opened=bits
    | some _ => free out.opened+1=free bits := by
  let answer := (NativeSplitBank.query 3 h s.store.bank r.first r.last).state
  cases chosen : NativeColdPivot.pick slots d f r bits s answer with
  | none =>
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r bits s
      (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from chosen]
  | some p =>
    have fresh := (NativeColdPivot.found slots d f r bits s answer chosen).2.2.2.2.2.2.1
    simp only [NativeColdPivot.step,show NativeColdPivot.pick slots d f r bits s
      (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some p from chosen,NativeColdPivot.openChild]
    exact NativeSplitService.vacant bits p.index fresh

theorem scanned (fuel : Nat) (r : Range h) (s : Acc A T g h m M) :
    Balance 1 s (scan slots c d f serve fuel r s) := by
  induction fuel generalizing r s with
  | zero => exact ⟨by change s.probes+2*s.starts≤s.probes+1+2*s.starts;omega,rfl⟩
  | succ fuel ih =>
    let out := NativeColdPivot.step slots c d f r s.opened s.state
    have physical := now slots c d f r s.opened s.state
    change (match out.pivot with | none => out.opened=s.opened | some _ => free out.opened+1=free s.opened) at physical
    cases chosen : out.pivot with
    | none =>
      rw [chosen] at physical
      simp only [scan,show (NativeColdPivot.step slots c d f r s.opened s.state).pivot=none from chosen]
      refine ⟨by change s.probes+1+2*s.starts≤s.probes+1+2*s.starts;rfl,?_⟩
      change s.starts+free out.opened=s.starts+free s.opened;rw [physical]
    | some p =>
      rw [chosen] at physical
      let child := d.bounds.get p.index
      let start := {s with state:=out.physical,opened:=out.opened,probes:=s.probes+1,starts:=s.starts+1}
      let left := if before : r.first.val<child.first.val then scan slots c d f serve fuel (NativeColdIntervals.left r child before) start else start
      let center := hot serve p.index (serve.first p) left
      let rest := if after_ : child.last.val<r.last.val then scan slots c d f serve fuel (NativeColdIntervals.right r child after_) center else center
      have first : Balance 1 start left := by dsimp only [left];split <;> first | apply ih | apply idle
      have second : Balance 1 center rest := by dsimp only [rest];split <;> first | apply ih | apply idle
      simp only [scan,show (NativeColdPivot.step slots c d f r s.opened s.state).pivot=some p from chosen]
      change Balance 1 s rest
      obtain ⟨a,b⟩ := first
      obtain ⟨u,v⟩ := second
      change left.probes+2*(s.starts+1)≤s.probes+1+1+2*left.starts at a
      change left.starts+free left.opened=s.starts+1+free out.opened at b
      change rest.probes+2*left.starts≤left.probes+1+2*rest.starts at u
      change rest.starts+free rest.opened=left.starts+free left.opened at v
      exact ⟨by omega,by omega⟩

theorem fees (xs : List (Item M h m)) (s : Acc A T g h m M) :
    Balance xs.length s (sweep slots c d f serve xs s) := by
  induction xs generalizing s with
  | nil => exact idle 0 s
  | cons item tail ih =>
    cases item with
    | cold r =>
      let next := scan slots c d f serve (NativeColdOrder.length r) r s
      let final := sweep slots c d f serve tail next
      obtain ⟨a,b⟩ := scanned slots c d f serve (NativeColdOrder.length r) r s
      obtain ⟨u,v⟩ := ih next
      change next.probes+2*s.starts≤s.probes+1+2*next.starts at a
      change final.probes+2*next.starts≤next.probes+tail.length+2*final.starts at u
      change Balance (tail.length+1) s final
      exact ⟨by omega,v.trans b⟩
    | hot i cache =>
      obtain ⟨a,b⟩ := ih (hot serve i cache s)
      let out := sweep slots c d f serve tail (hot serve i cache s)
      change out.probes+2*s.starts≤s.probes+tail.length+2*out.starts at a
      change Balance (tail.length+1) s out
      exact ⟨by omega,b⟩

end UndirectedSSSP.NativeColdOrderCost
