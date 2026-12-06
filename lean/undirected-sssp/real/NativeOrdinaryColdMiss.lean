import NativeOrdinaryWorldProbes
import NativeCappedMarks

/-! Every cold interval carried out of a sweep has a concrete failed
probe at an earlier tag mask and actual intermediate world. Physical
fuel suffices for both residuals, so exhausting fuel creates no interval. -/
namespace UndirectedSSSP.NativeOrdinaryColdMiss
open NativeOrdinaryWorldSweep (Driver Acc hot sweep scan)
open NativeOrdinaryWorldProbes (Valid)
open NativeColdOrder (Item length)
open NativeColdIntervals (Range)
variable {A S M : Type} {h k : Nat}
variable (d : Driver A S M h k) (good : S→Prop)

structure Known (s : Acc S M h k) : Prop where
  world : good s.state
  cold : ∀r,Item.cold r∈s.reverse → ∃ world bits,good world ∧ (d.probe r bits world).2.2=none ∧
    ∀i,bits.get i=true → s.opened.get i=true

variable (valid : Valid d) (probe : ∀r bits s,good s→good (d.probe r bits s).1)
variable (visit : ∀i m s,good s → good (d.visit i m s).1)
include visit in
theorem warm (i : Fin (k+1)) (m : M) (s : Acc S M h k) (old : Known d good s) :
    Known d good (hot d i m s) := by
  refine ⟨visit _ _ _ old.world,?_⟩
  intro r found
  apply old.cold r
  change Item.cold r∈(match (d.visit i m s.state).2 with | none => s.reverse | some v => .hot i v::s.reverse) at found
  split at found
  · exact found
  · exact (List.mem_cons.mp found).resolve_left (by intro h;cases h)

include valid probe visit in
theorem within_ (fuel : Nat) (r : Range h) (s : Acc S M h k) (enough : length r≤fuel) (old : Known d good s) :
    Known d good (scan d fuel r s) := by
  induction fuel generalizing r s with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    have bits := valid.flags r s.opened s.state
    change (match out.2.2 with | none => out.2.1=s.opened | some p => s.opened.get p.index=false ∧
      out.2.1=NativeGapRelease.mark s.opened p.index) at bits
    cases yes : out.2.2 with
    | none =>
      rw [yes] at bits
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from yes]
      refine ⟨probe _ _ _ old.world,?_⟩
      intro v saved
      rcases List.mem_cons.mp saved with same|past
      · obtain rfl := Item.cold.inj same
        exact ⟨s.state,s.opened,old.world,yes,fun i hi => by change out.2.1.get i=true;rw [bits];exact hi⟩
      · obtain ⟨w,t,ok,fail,mono⟩ := old.cold _ past
        exact ⟨w,t,ok,fail,fun i hi => by change out.2.1.get i=true;rw [bits];exact mono i hi⟩
    | some p =>
      rw [yes] at bits
      let sub := d.child.bounds.get p.index
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      have now : Known d good start := by
        refine ⟨probe _ _ _ old.world,?_⟩
        intro v past
        obtain ⟨w,t,ok,fail,mono⟩ := old.cold v past
        refine ⟨w,t,ok,fail,?_⟩
        intro i hi
        change out.2.1.get i=true
        rw [bits.2,NativeCappedMarks.get]
        split
        · rfl
        · exact mono i hi
      have smaller := NativeColdOrder.excludes r sub (valid.position r s.opened s.state p yes)
      let left := if b : r.first.val<sub.first.val then scan d fuel (NativeColdIntervals.left r sub b) start else start
      have kept : Known d good left := by
        dsimp only [left];split
        · rename_i b
          exact ih (NativeColdIntervals.left r sub b) start (Nat.le_of_lt_succ ((smaller.1 b).trans_le enough)) now
        · exact now
      let mid := hot d p.index (d.start p) left
      have middle : Known d good mid := warm d good visit _ _ left kept
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from yes]
      split
      · rename_i b
        exact ih (NativeColdIntervals.right r sub b) mid (Nat.le_of_lt_succ ((smaller.2 b).trans_le enough)) middle
      · exact middle

include valid probe visit in
theorem actual (items : List (Item M h k)) (s : Acc S M h k) (old : Known d good s) :
    Known d good (sweep d items s) := by
  induction items generalizing s with
  | nil => exact old
  | cons item items ih =>
    cases item with
    | cold r => exact ih _ (within_ d good valid probe visit (length r) r s le_rfl old)
    | hot i mem => exact ih _ (warm d good visit i mem s old)

end UndirectedSSSP.NativeOrdinaryColdMiss
