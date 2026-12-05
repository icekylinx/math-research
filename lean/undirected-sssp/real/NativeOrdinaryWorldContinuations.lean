import NativeOrdinaryWorldSweep

/-! Follow each warm child's checkpoint through one real stateful sweep.
Only old work items and freshly opened children can be served. Entries
retained during this sweep are first eligible at a later parent visit. -/
namespace UndirectedSSSP.NativeOrdinaryWorldContinuations
open NativeOrdinaryWorldSweep (Driver Acc hot scan sweep)
open NativeColdOrder (Item length)
open NativeColdIntervals (Range)
variable {A S M : Type} {h k : Nat}

def Backed (P : M→Prop) (xs : List (Item M h k)) : Prop :=
  ∀i m,Item.hot i m∈xs→P m

theorem reverse {P : M→Prop} {xs : List (Item M h k)} (ok : Backed P xs) : Backed P xs.reverse :=
  fun i m found => ok i m (List.mem_reverse.mp found)

structure License (d : Driver A S M h k) (before after : M→Prop) : Prop where
  first : ∀p,before (d.start p)
  visit : ∀i m s z,before m→(d.visit i m s).2=some z→after z

variable (d : Driver A S M h k) (before after : M→Prop) (law : License d before after)
include law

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
      exact law.visit _ _ _ _ was eq
    · exact saved j x previous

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
      have middle := warm d before after law p.index (d.start p) left (law.first p) lower
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from hit]
      split
      · exact ih _ mid middle
      · exact middle

theorem swept (xs : List (Item M h k)) (s : Acc S M h k) (old : Backed before xs) (saved : Backed after s.reverse) :
    Backed after (sweep d xs s).reverse := by
  induction xs generalizing s with
  | nil => exact saved
  | cons x xs ih =>
    have tail : Backed before xs := fun i m found => old i m (List.mem_cons_of_mem _ found)
    cases x with
    | cold r => exact ih (scan d (length r) r s) tail (scanned d before after law (length r) r s saved)
    | hot i m => exact ih _ tail (warm d before after law i m s (old i m List.mem_cons_self) saved)

end UndirectedSSSP.NativeOrdinaryWorldContinuations
