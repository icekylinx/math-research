import NativeOrdinaryWorldCalls
import NativeOrdinaryWorldContinuations

/-! A first visit may use the key and frame of the actual probe that
selected it. The same fact is carried through the output log and the
live memo list; no license for fabricated pivots is needed. -/
namespace UndirectedSSSP.NativeOrdinarySelectedContinuations
open NativeOrdinaryWorldSweep (Driver Acc hot scan sweep)
open NativeOrdinaryWorldContinuations (Backed)
open NativeColdOrder (Item length)
open NativeColdIntervals (Range)
variable {A S M : Type} {h k : Nat}
variable (d : Driver A S M h k) (before after : M→Prop)
variable (first : ∀ r tags s p,(d.probe r tags s).2.2=some p → before (d.start p))
variable (visit : ∀ i m s z,before m → (d.visit i m s).2=some z → after z)

include visit in
theorem warm (i : Fin (k+1)) (m : M) (s : Acc S M h k) (was : before m) (saved : Backed after s.reverse) :
    Backed after (hot d i m s).reverse := by
  intro j x held
  simp only [hot] at held
  cases eq : (d.visit i m s.state).2 with
  | none => rw [eq] at held;exact saved j x held
  | some y =>
    rw [eq] at held
    rcases List.mem_cons.mp held with same|previous
    · obtain ⟨rfl,rfl⟩ := Item.hot.inj same
      exact visit _ _ _ _ was eq
    · exact saved j x previous

include first visit in
theorem scanned (fuel : Nat) (r : Range h) (s : Acc S M h k) (saved : Backed after s.reverse) :
    Backed after (scan d fuel r s).reverse := by
  induction fuel generalizing r s with
  | zero =>
    intro i m held
    exact saved i m (by simpa only [scan,List.mem_cons,reduceCtorEq,false_or] using held)
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    cases hit : out.2.2 with
    | none =>
      intro i m held
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from hit,List.mem_cons,reduceCtorEq,false_or] at held
      exact saved i m held
    | some p =>
      let child := d.child.bounds.get p.index
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let left := if pre : r.first.val<child.first.val then scan d fuel (NativeColdIntervals.left r child pre) start else start
      have lower : Backed after left.reverse := by
        dsimp only [left];split
        · exact ih _ _ saved
        · exact saved
      let mid := hot d p.index (d.start p) left
      have middle := warm d before after visit p.index (d.start p) left (first r s.opened s.state p hit) lower
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from hit]
      split
      · exact ih _ mid middle
      · exact middle

include first visit in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) (old : Backed before xs) (saved : Backed after s.reverse) :
    Backed after (sweep d xs s).reverse := by
  induction xs generalizing s with
  | nil => exact saved
  | cons x xs ih =>
    have tail : Backed before xs := fun i m found => old i m (List.mem_cons_of_mem _ found)
    cases x with
    | cold r => exact ih (scan d (length r) r s) tail (scanned d before after first visit (length r) r s saved)
    | hot i m => exact ih _ tail (warm d before after visit i m s (old i m List.mem_cons_self) saved)

include first in
theorem called (fuel : Nat) (r : Range h) (s : Acc S M h k) :
    ∀c∈NativeOrdinaryWorldCalls.scan d fuel r s,before c.memo := by
  induction fuel generalizing r s with
  | zero => simp [NativeOrdinaryWorldCalls.scan]
  | succ fuel ih =>
    intro call held
    let out := d.probe r s.opened s.state
    cases hit : out.2.2 with
    | none => simp only [NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=none from hit] at held;cases held
    | some p =>
      simp only [NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=some p from hit] at held
      rcases List.mem_append.mp held with left|rest
      · split at left
        · exact ih _ _ _ left
        · cases left
      · rcases List.mem_cons.mp rest with eq|right
        · subst call;exact first r s.opened s.state p hit
        · split at right
          · exact ih _ _ _ right
          · cases right

include first in
theorem calls (xs : List (Item M h k)) (s : Acc S M h k) (old : Backed before xs) :
    ∀c∈NativeOrdinaryWorldCalls.sweep d xs s,before c.memo := by
  induction xs generalizing s with
  | nil => simp [NativeOrdinaryWorldCalls.sweep]
  | cons x xs ih =>
    have tail : Backed before xs := fun i m found => old i m (List.mem_cons_of_mem _ found)
    cases x with
    | cold r =>
      intro c found
      rcases List.mem_append.mp found with left|right
      · exact called d before first _ _ _ _ left
      · exact ih _ tail _ right
    | hot i m =>
      intro c found
      rcases List.mem_cons.mp found with eq|right
      · subst c;exact old i m List.mem_cons_self
      · exact ih _ tail _ right

end UndirectedSSSP.NativeOrdinarySelectedContinuations
