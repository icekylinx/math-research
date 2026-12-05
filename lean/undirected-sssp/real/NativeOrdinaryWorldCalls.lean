import NativeOrdinaryWorldContinuations

/-! The child callbacks of the shared-bank sweep in execution order, with
the world the callback actually observes after all earlier deposits. This
includes calls that retire their child and therefore leave no live memo. -/
namespace UndirectedSSSP.NativeOrdinaryWorldCalls
open NativeOrdinaryWorldSweep (Driver Acc hot)
open NativeOrdinaryWorldContinuations (Backed)
open NativeColdIntervals (Range)
open NativeColdOrder (Item)
variable {A S M : Type} {h k : Nat}

structure Call (S M : Type) (k : Nat) where
  index : Fin (k+1)
  memo : M
  before : S

variable (d : Driver A S M h k)
local notation "run" => NativeOrdinaryWorldSweep.scan d

def scan : Nat→Range h→Acc S M h k→List (Call S M k)
  | 0,_,_ => []
  | fuel+1,r,s =>
    let out := d.probe r s.opened s.state
    match out.2.2 with
    | none => []
    | some p =>
      let c := d.child.bounds.get p.index
      let opened := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let left := if b : r.first.val<c.first.val then scan fuel (NativeColdIntervals.left r c b) opened else []
      let head := if b : r.first.val<c.first.val then run fuel (NativeColdIntervals.left r c b) opened else opened
      let mid := hot d p.index (d.start p) head
      let right := if b : c.last.val<r.last.val then scan fuel (NativeColdIntervals.right r c b) mid else []
      left ++ ⟨p.index,d.start p,head.state⟩ :: right

def sweep : List (Item M h k)→Acc S M h k→List (Call S M k)
  | [],_ => []
  | .cold r::xs,s => scan d (NativeColdOrder.length r) r s ++ sweep xs (run (NativeColdOrder.length r) r s)
  | .hot i m::xs,s => ⟨i,m,s.state⟩::sweep xs (hot d i m s)

theorem scan_count (fuel : Nat) (r : Range h) (s : Acc S M h k) :
    (run fuel r s).served=s.served+(scan d fuel r s).length := by
  induction fuel generalizing r s with
  | zero => simp [NativeOrdinaryWorldSweep.scan,scan]
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    cases seen : out.2.2 with
    | none => simp only [NativeOrdinaryWorldSweep.scan,scan,show (d.probe r s.opened s.state).2.2=none from seen,List.length_nil,Nat.add_zero]
    | some p =>
      let c := d.child.bounds.get p.index
      let opened := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let left := if b : r.first.val<c.first.val then scan d fuel (NativeColdIntervals.left r c b) opened else []
      let head := if b : r.first.val<c.first.val then run fuel (NativeColdIntervals.left r c b) opened else opened
      let mid := hot d p.index (d.start p) head
      have headBill : head.served=s.served+left.length := by
        dsimp only [head,left]
        split
        · exact ih _ opened
        · exact (Nat.add_zero _).symm
      have midBill : mid.served=head.served+1 := rfl
      simp only [NativeOrdinaryWorldSweep.scan,scan,show (d.probe r s.opened s.state).2.2=some p from seen]
      change (if b : c.last.val<r.last.val then run fuel (NativeColdIntervals.right r c b) mid else mid).served=
        s.served+(left++⟨p.index,d.start p,head.state⟩::(if b : c.last.val<r.last.val then scan d fuel (NativeColdIntervals.right r c b) mid else [])).length
      split
      · rename_i b
        rw [ih _ mid,List.length_append,List.length_cons,midBill,headBill]
        omega
      · rename_i b
        rw [List.length_append,List.length_cons,List.length_nil,midBill,headBill]
        omega

theorem sweep_count (xs : List (Item M h k)) (s : Acc S M h k) :
    (NativeOrdinaryWorldSweep.sweep d xs s).served=s.served+(sweep d xs s).length := by
  induction xs generalizing s with
  | nil => simp [NativeOrdinaryWorldSweep.sweep,sweep]
  | cons x xs ih =>
    cases x with
    | cold r =>
      simp only [NativeOrdinaryWorldSweep.sweep,sweep,ih,scan_count,List.length_append,Nat.add_assoc]
    | hot i m =>
      simp only [NativeOrdinaryWorldSweep.sweep,sweep,ih,List.length_cons]
      change s.served+1+_ = s.served+(_+1)
      omega

variable (P : M→Prop) (fresh : ∀p,P (d.start p))
include fresh

theorem scanned (fuel : Nat) (r : Range h) (s : Acc S M h k) :
    ∀c∈scan d fuel r s,P c.memo := by
  induction fuel generalizing r s with
  | zero => simp [scan]
  | succ fuel ih =>
    intro call held
    simp only [scan] at held
    split at held
    · cases held
    · rcases List.mem_append.mp held with left|rest
      · split at left
        · exact ih _ _ _ left
        · cases left
      · rcases List.mem_cons.mp rest with eq|right
        · subst call;exact fresh _
        · split at right
          · exact ih _ _ _ right
          · cases right

theorem backed (xs : List (Item M h k)) (s : Acc S M h k) (old : Backed P xs) :
    ∀c∈sweep d xs s,P c.memo := by
  induction xs generalizing s with
  | nil => simp [sweep]
  | cons x xs ih =>
    have tail : Backed P xs := fun i m found => old i m (List.mem_cons_of_mem _ found)
    cases x with
    | cold r =>
      intro c found
      rcases List.mem_append.mp found with left|right
      · exact scanned d P fresh _ _ _ _ left
      · exact ih _ tail _ right
    | hot i m =>
      intro c found
      rcases List.mem_cons.mp found with eq|right
      · subst c;exact old i m List.mem_cons_self
      · exact ih _ tail _ right

end UndirectedSSSP.NativeOrdinaryWorldCalls
