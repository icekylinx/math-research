import NativeSoftBodyAuxProgram
import NativeCappedCallTrace

/-! Propagate an auxiliary-state invariant using just the child callbacks
that the capped traversal actually selects, including their incoming state. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyCallbackInvariant
open NativeCappedAuxSweep (Action Context pure bind map rebase log issued snapshot)
open NativeColdIntervals (Range)
open NativeColdOrder (Acc Service Item)
open NativeColdPhysical (State)
open NativeColdPivot (Directory)
open NativeCappedSweep (Step)
open NativeCappedCallTrace (Call)
variable {ctx : Context K U} (Q : U → Prop)

def Keeps {X : Type*} {start : K} {observe : X → K} {ref : X} (a : Action ctx start observe ref) : Prop :=
  ∀u,ctx.ready start u → ctx.allowed (observe ref) → Q u → Q (a.eval u).2

theorem idle (observe : X → K) (x : X) : Keeps (ctx:=ctx) Q (pure observe x) :=
  fun _ _ _ h => h

theorem sequence {s : K} {first : X → K} {x : X} (op : Action ctx s first x)
    {last : Y → K} {ref : X → Y} (next : ∀v,Action ctx (first v) last (ref v))
    (head : Keeps Q op) (tail : Keeps Q (next x)) : Keeps Q (bind op next) := by
  intro u ok allowed held
  have before := (next x).prior allowed
  have good := op.correct u ok before
  change Q ((next (op.eval u).1).eval (op.eval u).2).2
  rw [good.1]
  exact tail _ good.2 allowed (head _ ok before held)

theorem rebased {a b : K} {observe : X → K} {x : X} (same : a=b) (op : Action ctx a observe x)
    (kept : Keeps Q op) : Keeps Q (rebase same op) := by subst b;exact kept

theorem mapped {start : K} {first : X → K} {x : X} (op : Action ctx start first x) (last : Y → K) (f : X → Y)
    (same : ∀v,last (f v)=first v) (kept : Keeps Q op) : Keeps Q (map op last f same) := by
  apply sequence _ _ _ kept
  exact rebased Q (same x) _ (idle Q _ _)

theorem optNone {d : Option A} (eq : d=none) {B : Type*} (left : d=none → B)
    (right : ∀a,d=some a → B) :
    Option.rec (motive:=fun a => d=a → B) left right d rfl=left eq := by subst d;rfl

theorem optSome {d : Option A} {a : A} (eq : d=some a) {B : Type*} (left : d=none → B)
    (right : ∀a,d=some a → B) :
    Option.rec (motive:=fun a => d=a → B) left right d rfl=right a eq := by subst d;rfl

theorem elimProof {u x y : A} (h : x=y) {B : Type*} (run : u=x → B) (proof : u=y) :
    (Eq.rec (motive:=fun y _ => u=y → B) run h) proof=run (proof.trans h.symm) := by subst y;rfl

theorem recast {a b : K} {first last : X → K} {x y : X} (atStart : a=b) (obs : first=last) (ref : x=y)
    (op : Action ctx a first x) (eq : Action ctx a first x=Action ctx b last y)
    (held : Keeps Q op) : Keeps Q (cast eq op) := by
  subst b;subst last;subst y;exact held

theorem transferred {start : K} {observe : X → K} {x y : X} (op : Action ctx start observe x)
    (eq : Action ctx start observe y=Action ctx start observe x) (same : y=x) (held : Keeps Q op) :
    Keeps Q (Eq.mpr eq op) := by subst y;exact held

variable {A T M U : Type} {ctx : Context (NativeCappedAuxSweep.Log A T g) U}
variable (rule : Step A T g h m) (stable : ∀r bits s,log (rule r bits s).physical=log s)
variable (d : Directory h m) (serve : Service A T g h m M)
variable (visit : ∀i memo s,Action ctx (log s) issued (serve.visit i memo s)) (P : U → Prop)

def Safe (e : Call A T M g h m) := Keeps P (visit e.index e.memo e.before)

theorem hot (i : Fin (m+1)) (memo : M) (a : Acc A T g h m M)
    (kept : Safe serve visit P ⟨i,memo,a.state⟩) :
    Keeps P (NativeCappedAuxSweep.hot serve visit i memo a) :=
  mapped _ _ _ _ _ kept

theorem scan (n : Nat) (r : Range h) (a : Acc A T g h m M)
    (inside : ∀e∈NativeCappedCallTrace.scan rule d serve n r a, Safe serve visit P e) :
    Keeps P (NativeCappedAuxSweep.scan rule stable d serve visit n r a) := by
  induction n generalizing r a with
  | zero => exact fun _ _ _ held => held
  | succ n ih =>
    cases chosen : (rule r a.opened a.state).pivot with
    | none =>
      unfold NativeCappedAuxSweep.scan
      simp only [optNone chosen,elimProof]
      apply transferred
      · simp only [NativeCappedSweep.scan,chosen]
      apply rebased
      exact fun _ _ _ held => held
    | some pivot =>
      unfold NativeCappedAuxSweep.scan
      simp only [optSome chosen,elimProof]
      let child := d.bounds.get pivot.index
      let out := rule r a.opened a.state
      let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let head := if e : r.first.val<child.first.val then NativeCappedSweep.scan rule d serve n (NativeColdIntervals.left r child e) next else next
      let mid := NativeColdOrder.hot serve pivot.index (serve.first pivot) head
      let before := if e : r.first.val<child.first.val then NativeCappedCallTrace.scan rule d serve n (NativeColdIntervals.left r child e) next else []
      let after := if e : child.last.val<r.last.val then NativeCappedCallTrace.scan rule d serve n (NativeColdIntervals.right r child e) mid else []
      have listed : ∀e∈before++⟨pivot.index,serve.first pivot,head.state⟩::after,Safe serve visit P e := by
        intro e mem
        apply inside e
        simpa only [NativeCappedCallTrace.scan,chosen] using mem
      apply transferred
      · simp only [NativeCappedSweep.scan,chosen]
      apply rebased
      apply sequence
      · apply sequence
        · split
          · rename_i lower
            apply transferred
            · simp only [dite_eq_left lower]
            apply ih
            intro e mem
            exact listed e (List.mem_append_left _ (by simpa only [before,child,dite_eq_left lower] using mem))
          · rename_i lower
            apply transferred
            · simp only [dite_eq_right lower]
            exact fun _ _ _ held => held
        · exact hot _ _ _ _ _ _ (listed _ (List.mem_append_right _ List.mem_cons_self))
      · split
        · rename_i upper
          apply transferred
          · simp only [dite_eq_left upper]
          apply ih
          intro e mem
          apply listed e
          apply List.mem_append_right
          apply List.mem_cons_of_mem
          simpa only [after,child,dite_eq_left upper] using mem
        · rename_i upper
          apply transferred
          · simp only [dite_eq_right upper]
          exact fun _ _ _ held => held

theorem sweep (items : List (Item M h m)) (a : Acc A T g h m M)
    (inside : ∀e∈NativeCappedCallTrace.sweep rule d serve items a,Safe serve visit P e) :
    Keeps P (NativeCappedAuxSweep.sweep rule stable d serve visit items a) := by
  induction items generalizing a with
  | nil => exact fun _ _ _ held => held
  | cons item tail ih =>
    cases item with
    | cold r =>
      apply sequence
      · apply scan
        exact fun e hit => inside e (List.mem_append_left _ hit)
      · apply ih
        exact fun e hit => inside e (List.mem_append_right _ hit)
    | hot i memo =>
      apply sequence
      · exact hot _ _ _ _ _ _ (inside _ List.mem_cons_self)
      · apply ih
        exact fun e hit => inside e (List.mem_cons_of_mem _ hit)

end UndirectedSSSP.NativeSoftBodyCallbackInvariant
