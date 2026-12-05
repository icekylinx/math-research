import NativeOrdinaryOutputAgenda
import NativeOrdinaryWorldCalls

/-! A value observed in the middle of an interleaved physical scan remains
available after all later callbacks. The proof follows the real split order. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryReadingRetention
open scoped NNReal
open NativeOrdinaryWorldSweep (Driver Acc hot)
open NativeOrdinaryWorldCalls (Call)
open NativeColdIntervals (Range)
open NativeColdOrder (Item)
variable {A S M R : Type} [Preorder R] {h k : Nat} (d : Driver A S M h k) (value : S→R)
variable (probed : ∀r tags s,value (d.probe r tags s).1≤value s)
variable (served : ∀i m s,value (d.visit i m s).1≤value s)
local notation "scan" => NativeOrdinaryWorldSweep.scan d
local notation "sweep" => NativeOrdinaryWorldSweep.sweep d
local notation "calls" => NativeOrdinaryWorldCalls.scan d
local notation "allCalls" => NativeOrdinaryWorldCalls.sweep d
private abbrev observed (c : Call S M k) : R := value (d.visit c.index c.memo c.before).1

include probed served in
private theorem scans (fuel : Nat) (r : Range h) (s : Acc S M h k) : value (scan fuel r s).state≤value s.state :=
  NativeOrdinaryWorldEffects.scan_ d (fun a b => value b≤value a) (fun _ => le_rfl) (fun a b => b.trans a) probed served fuel r s

include probed served in
private theorem sweeps (xs : List (Item M h k)) (s : Acc S M h k) : value (sweep xs s).state≤value s.state :=
  NativeOrdinaryWorldEffects.swept d (fun a b => value b≤value a) (fun _ => le_rfl) (fun a b => b.trans a) probed served xs s

include probed served in
theorem scanned (fuel : Nat) (r : Range h) (s : Acc S M h k) :
    ∀c∈calls fuel r s,value (scan fuel r s).state≤observed d value c := by
  induction fuel generalizing r s with
  | zero => simp [NativeOrdinaryWorldCalls.scan]
  | succ fuel ih =>
    let res := d.probe r s.opened s.state
    cases hit : res.2.2 with
    | none =>
      simp [NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=none from hit]
    | some p =>
      let c := d.child.bounds.get p.index
      let opened := {s with state:=res.1,opened:=res.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let head := if b : r.first.val<c.first.val then scan fuel (NativeColdIntervals.left r c b) opened else opened
      let left := if b : r.first.val<c.first.val then calls fuel (NativeColdIntervals.left r c b) opened else []
      let mid := hot d p.index (d.start p) head
      let tail := if b : c.last.val<r.last.val then scan fuel (NativeColdIntervals.right r c b) mid else mid
      let right := if b : c.last.val<r.last.val then calls fuel (NativeColdIntervals.right r c b) mid else []
      have later : value tail.state≤value mid.state := by
        dsimp only [tail]
        split
        next => exact scans d value probed served _ _ _
        next => exact le_rfl
      have center : value mid.state≤value head.state := served _ _ _
      simp only [NativeOrdinaryWorldCalls.scan,NativeOrdinaryWorldSweep.scan,
        show (d.probe r s.opened s.state).2.2=some p from hit]
      change ∀z∈left++⟨p.index,d.start p,head.state⟩::right,value tail.state≤observed d value z
      intro z member
      rcases List.mem_append.mp member with lower|others
      · have prior : value head.state≤observed d value z := by
          dsimp only [head,left] at lower ⊢
          split at lower
          next below => rw [dite_eq_left below];exact ih _ _ z lower
          next => cases lower
        exact later.trans (center.trans prior)
      · rcases List.mem_cons.mp others with eq|upper
        · subst z
          exact later
        · dsimp only [tail,right] at upper ⊢
          split at upper
          next above => rw [dite_eq_left above];exact ih _ _ z upper
          next => cases upper

include probed served in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) :
    ∀c∈allCalls xs s,value (sweep xs s).state≤observed d value c := by
  induction xs generalizing s with
  | nil => simp [NativeOrdinaryWorldCalls.sweep]
  | cons x xs ih =>
    cases x with
    | cold r =>
      simp only [NativeOrdinaryWorldCalls.sweep,NativeOrdinaryWorldSweep.sweep]
      intro c member
      rcases List.mem_append.mp member with lo|hi
      · exact (sweeps d value probed served _ _).trans (scanned d value probed served _ r s c lo)
      · exact ih _ c hi
    | hot i m =>
      simp only [NativeOrdinaryWorldCalls.sweep,NativeOrdinaryWorldSweep.sweep]
      intro c member
      rcases List.mem_cons.mp member with eq|hi
      · subst c
        exact sweeps d value probed served _ _
      · exact ih _ c hi

end UndirectedSSSP.NativeOrdinaryReadingRetention
