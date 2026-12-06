import NativeOrdinaryWorldCalls

/-! Consecutive physical callbacks observe the receive bank left by their predecessor, including callbacks inside a newly split cold range. -/
set_option quotPrecheck false
namespace UndirectedSSSP.NativeOrdinaryMailboxTrace
open NativeOrdinaryWorldSweep (Driver Acc hot)
open NativeOrdinaryWorldCalls (Call)
open NativeColdIntervals (Range)
open NativeColdOrder (Item)

inductive Trace {B E : Type} (before after : E→B) : B→List E→B→Prop
  | nil (b : B) : Trace before after b [] b
  | cons (e : E) {es b} : Trace before after (after e) es b →
      Trace before after (before e) (e::es) b

variable {B E : Type} {before after : E→B}

theorem append {x y z : B} {as bs : List E}
    (left : Trace before after x as y) (right : Trace before after y bs z) :
    Trace before after x (as++bs) z := by
  induction left with
  | nil => exact right
  | cons e _ ih => exact .cons e (ih right)

theorem suffix {x z : B} (old : List E) (e : E) (rest : List E)
    (h : Trace before after x (old++e::rest) z) : Trace before after (after e) rest z := by
  induction old generalizing x with
  | nil => cases h with | cons _ tail => exact tail
  | cons a as ih => cases h with | cons _ tail => exact ih tail

theorem first {x z : B} {es : List E} (h : Trace before after x es z)
    (waiting : B→Prop) (accept : E→Prop)
    (kept : ∀e,waiting (before e) → ¬accept e → waiting (after e)) (initial : waiting x) :
    waiting z ∨ ∃ls e rs, es=ls++e::rs ∧ accept e ∧ waiting (before e) ∧ ∀c∈ls,¬accept c := by
  induction h with
  | nil => exact .inl initial
  | cons e h ih =>
    by_cases hit : accept e
    · exact .inr ⟨[],e,_,rfl,hit,initial,by simp⟩
    · rcases ih (kept e initial hit) with final|⟨ls,c,rs,eq,found,paid,prior⟩
      · exact .inl final
      · refine .inr ⟨e::ls,c,rs,congrArg (List.cons e) eq,found,paid,?_⟩
        intro a member
        rcases List.mem_cons.mp member with rfl|tail
        · exact hit
        · exact prior _ tail

/-- A designated future receiver excludes the case where the envelope simply remains pending throughout the interval. -/
theorem byReceiver {x z : B} {prior tail : List E} {target : E}
    (tr : Trace before after x (prior++target::tail) z)
    (waiting : B→Prop) (accept : E→Prop) (kept : ∀e,waiting (before e) → ¬accept e → waiting (after e))
    (initial : waiting x) (hit : accept target) :
    ∃ls c rs,prior++[target]=ls++c::rs ∧ accept c ∧ waiting (before c) ∧ ∀b∈ls,¬accept b := by
  induction prior generalizing x with
  | nil =>
    cases tr with
    | cons _ tail_ => exact ⟨[],target,[],rfl,hit,initial,by simp⟩
  | cons a as ih =>
    cases tr with
    | cons _ tail_ =>
      by_cases now : accept a
      · exact ⟨[],a,as++[target],rfl,now,initial,by simp⟩
      · obtain ⟨ls,c,rs,eq,accepted,pending,none_⟩ := ih tail_ (kept a initial now)
        refine ⟨a::ls,c,rs,congrArg (List.cons a) eq,accepted,pending,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|mem
        · exact now
        · exact none_ _ mem

variable {A S M : Type} {h k : Nat} (d : Driver A S M h k) (bank : S→B)
variable (probe : ∀r flags s,bank (d.probe r flags s).1=bank s)
local notation "before_" => fun (c : Call S M k) => bank c.before
local notation "after_" => fun (c : Call S M k) => bank (d.visit c.index c.memo c.before).1
local notation "T" => Trace before_ after_
local notation "run" => NativeOrdinaryWorldSweep.scan d
local notation "log_" => NativeOrdinaryWorldCalls.scan d

include probe in
theorem scanned (fuel : Nat) (r : Range h) (s : Acc S M h k) :
    T (bank s.state) (log_ fuel r s) (bank (run fuel r s).state) := by
  induction fuel generalizing r s with
  | zero => exact .nil _
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    cases eq : out.2.2 with
    | none =>
      simp only [NativeOrdinaryWorldSweep.scan,NativeOrdinaryWorldCalls.scan,
        show (d.probe r s.opened s.state).2.2=none from eq,probe]
      exact .nil _
    | some p =>
      let c := d.child.bounds.get p.index
      let opened := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let l := if b : r.first.val<c.first.val then log_ fuel (NativeColdIntervals.left r c b) opened else []
      let head := if b : r.first.val<c.first.val then run fuel (NativeColdIntervals.left r c b) opened else opened
      let mid := hot d p.index (d.start p) head
      have left : T (bank s.state) l (bank head.state) := by
        rw [←probe r s.opened s.state]
        dsimp only [l,head]
        split
        · exact ih _ opened
        · exact .nil _
      simp only [NativeOrdinaryWorldSweep.scan,NativeOrdinaryWorldCalls.scan,
        show (d.probe r s.opened s.state).2.2=some p from eq]
      change T _ (l++⟨p.index,d.start p,head.state⟩::(if b : c.last.val<r.last.val then
        log_ fuel (NativeColdIntervals.right r c b) mid else []))
        (bank (if b : c.last.val<r.last.val then run fuel (NativeColdIntervals.right r c b) mid else mid).state)
      apply append left
      apply Trace.cons (before:=fun c : Call S M k => bank c.before) (after:=fun c => bank (d.visit c.index c.memo c.before).1) ⟨p.index,d.start p,head.state⟩
      split
      · exact ih _ mid
      · exact .nil _

include probe in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) :
    T (bank s.state) (NativeOrdinaryWorldCalls.sweep d xs s) (bank (NativeOrdinaryWorldSweep.sweep d xs s).state) := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons x xs ih =>
    cases x with
    | cold r => exact append (scanned d bank probe _ r s) (ih _)
    | hot i m => exact Trace.cons (before:=fun c : Call S M k => bank c.before) (after:=fun c => bank (d.visit c.index c.memo c.before).1) ⟨i,m,s.state⟩ (ih (hot d i m s))

end UndirectedSSSP.NativeOrdinaryMailboxTrace
