import NativeOrdinaryScopedSweep

/-! Locate each real callback in the corresponding enclosing world and live child history. -/
namespace UndirectedSSSP.NativeOrdinaryScopedCalls
open NativeOrdinaryWorldSweep (Driver Acc hot scan sweep)
open NativeColdOrder (Item)
open NativeColdIntervals (Range Within)
variable {A S M : Type} {h k : Nat}
variable (d : Driver A S M h k) (area : Range h) (prior later : M→Prop) (ok : S→Prop)

open NativeOrdinaryScopedSweep (Items Ready left right scanned swept warm)
open NativeOrdinaryWorldCalls (Call)

variable (test : ∀r bits s,Within area r → ok s→
  let out := d.probe r bits s
  ok out.1 ∧ ∀p,out.2.2=some p→Within r (d.child.bounds.get p.index) ∧ prior (d.start p))
variable (visit : ∀i m s,prior m → ok s→
  let out := d.visit i m s
  ok out.1 ∧ ∀z,out.2=some z → later z)

include test visit in
theorem scanned_ (fuel : Nat) (r : Range h) (s : Acc S M h k) (inside : Within area r)
    (old : Ready area later ok s) :
    ∀c∈NativeOrdinaryWorldCalls.scan d fuel r s,prior c.memo ∧ ok c.before := by
  induction fuel generalizing r s with
  | zero => simp [NativeOrdinaryWorldCalls.scan]
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    obtain ⟨done_,selected⟩ := test r s.opened s.state inside old.1
    cases hit : out.2.2 with
    | none => simp [NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=none from hit]
    | some p =>
      let c := d.child.bounds.get p.index
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let first := if b : r.first.val<c.first.val then scan d fuel (NativeColdIntervals.left r c b) start else start
      let mid := hot d p.index (d.start p) first
      obtain ⟨sub,paid⟩ := selected p hit
      have initial : Ready area later ok start := ⟨done_,old.2⟩
      have early : Ready area later ok first := by
        dsimp only [first]
        split
        · exact scanned d area prior later ok test visit fuel _ start (left area inside sub _) initial
        · exact initial
      have middle := warm d area prior later ok visit p.index (d.start p) first paid early
      intro call listed
      simp only [NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=some p from hit] at listed
      rcases List.mem_append.mp listed with pre|rest
      · split at pre
        · exact ih _ start (left area inside sub _) initial call pre
        · cases pre
      · rcases List.mem_cons.mp rest with eq|post
        · subst call
          exact ⟨paid,early.1⟩
        · split at post
          · exact ih _ mid (right area inside sub _) middle call post
          · cases post

include test visit in
theorem swept_ (xs : List (Item M h k)) (s : Acc S M h k) (items : Items area prior xs)
    (old : Ready area later ok s) :
    ∀c∈NativeOrdinaryWorldCalls.sweep d xs s,prior c.memo ∧ ok c.before := by
  induction xs generalizing s with
  | nil => simp [NativeOrdinaryWorldCalls.sweep]
  | cons x xs ih =>
    have head := items x List.mem_cons_self
    have tail : Items area prior xs := fun z hz => items z (List.mem_cons_of_mem _ hz)
    intro call listed
    cases x with
    | cold r =>
      rcases List.mem_append.mp listed with first|rest
      · exact scanned_ d area prior later ok test visit _ r s head old call first
      · exact ih _ tail (scanned d area prior later ok test visit _ r s head old) call rest
    | hot i m =>
      rcases List.mem_cons.mp listed with first|rest
      · subst call
        exact ⟨head,old.1⟩
      · exact ih _ tail (warm d area prior later ok visit i m s head old) call rest

end UndirectedSSSP.NativeOrdinaryScopedCalls
