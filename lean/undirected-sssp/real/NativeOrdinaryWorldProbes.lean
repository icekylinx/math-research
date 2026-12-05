import NativeOrdinaryWorldSweep
import NativeCappedProbeCounts

/-! Count failed and successful probes of the stateful ordinary sweep.
Both child subranges see all previous callbacks' mailbox and bank
changes. Only the interval containment and the actual opening bits of
each probe are used in the count. -/
namespace UndirectedSSSP.NativeOrdinaryWorldProbes
open NativeColdIntervals (Range Within)
open NativeColdOrder (Item length)
open NativeOrdinaryWorldSweep (Driver Acc scan sweep hot)
open NativeCappedProbeCounts (cold)
open NativeSplitService (free)
variable {A S M : Type} {h k : Nat}

structure Valid (d : Driver A S M h k) : Prop where
  position : ∀r marks s p,(d.probe r marks s).2.2=some p → Within r (d.child.bounds.get p.index)
  flags : ∀r marks s,let out := d.probe r marks s
    match out.2.2 with
    | none => out.2.1=marks
    | some p => marks.get p.index=false ∧ out.2.1=NativeGapRelease.mark marks p.index

def Account (s t : Acc S M h k) : Prop :=
  t.probes+s.starts+cold s.reverse=s.probes+t.starts+cold t.reverse ∧
    t.starts+free t.opened=s.starts+free s.opened

private theorem idle (s : Acc S M h k) : Account s s := ⟨rfl,rfl⟩

private theorem combine {a b c : Acc S M h k} (one : Account a b) (two : Account b c) : Account a c := by
  obtain ⟨u,v⟩ := one
  obtain ⟨z,w⟩ := two
  exact ⟨by omega,w.trans v⟩

variable (d : Driver A S M h k) (valid : Valid d)
private theorem visit (i : Fin (k+1)) (m : M) (s : Acc S M h k) : Account s (hot d i m s) := by
  have kept : cold (hot d i m s).reverse=cold s.reverse := by simp only [hot];split <;> rfl
  exact ⟨by rw [kept];rfl,rfl⟩

include valid
theorem within (fuel : Nat) (r : Range h) (s : Acc S M h k) (enough : length r≤fuel) :
    Account s (scan d fuel r s) := by
  induction fuel generalizing r s with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    have flag := valid.flags r s.opened s.state
    change (match out.2.2 with | none => out.2.1=s.opened | some p => s.opened.get p.index=false ∧
      out.2.1=NativeGapRelease.mark s.opened p.index) at flag
    cases chosen : out.2.2 with
    | none =>
      rw [chosen] at flag
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from chosen]
      refine ⟨?_,?_⟩
      · change (s.probes+1)+s.starts+cold s.reverse=s.probes+s.starts+(cold s.reverse+1)
        omega
      · change s.starts+free out.2.1=_
        rw [flag]
    | some p =>
      rw [chosen] at flag
      have saved := NativeSplitService.vacant s.opened p.index flag.1
      change free (NativeGapRelease.mark s.opened p.index)+1=free s.opened at saved
      let part := d.child.bounds.get p.index
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      have initial : Account s start := by
        constructor
        · change (s.probes+1)+s.starts+cold s.reverse=s.probes+(s.starts+1)+cold s.reverse
          omega
        · change (s.starts+1)+free out.2.1=_
          rw [flag.2];omega
      have sub := NativeColdOrder.excludes r part (valid.position r s.opened s.state p chosen)
      let left := if before : r.first.val<part.first.val then scan d fuel (NativeColdIntervals.left r part before) start else start
      have lower : Account start left := by
        dsimp only [left];split
        · rename_i before;exact ih _ _ (by have := sub.1 before;omega)
        · exact idle _
      let middle := hot d p.index (d.start p) left
      have paid : Account s middle := combine (combine initial lower) (visit d _ _ _)
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from chosen]
      split
      · rename_i later
        exact combine paid (ih (NativeColdIntervals.right r part later) middle (by have := sub.2 later;omega))
      · exact paid

theorem counted (xs : List (Item M h k)) (s : Acc S M h k) : Account s (sweep d xs s) := by
  induction xs generalizing s with
  | nil => exact idle _
  | cons m xs ih => cases m with
    | cold r => exact combine (within d valid (length r) r s le_rfl) (ih _)
    | hot i m => exact combine (visit d i m s) (ih _)

end UndirectedSSSP.NativeOrdinaryWorldProbes
