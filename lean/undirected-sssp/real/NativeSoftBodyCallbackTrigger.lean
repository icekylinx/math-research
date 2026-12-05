import NativeSoftBodyCallbackFrames

/-! Any child call in the physical callback trace may establish a
persistent property, even if the callback occurs in a recursively
scanned cold interval or between other frames. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyCallbackTrigger
open NativeCappedAuxSweep (Context Action bind map pure rebase log issued snapshot)
open NativeSoftBodyCallbackInvariant (Keeps Safe optNone optSome elimProof)
open NativeCappedCallTrace (Call)
open NativeColdOrder (Service Acc Item)
open NativeCappedSweep (Step)
open NativeColdPivot (Directory)
open NativeColdPhysical (State)
open NativeColdIntervals (Range)
variable {ctx : Context K U} (Q : U → Prop)

def Hit {start : K} {observe : X → K} {ref : X} (op : Action ctx start observe ref) : Prop :=
  ∀u,ctx.ready start u → ctx.allowed (observe ref) → Q (op.eval u).2

theorem sequence {s : K} {first : X → K} {x : X} (op : Action ctx s first x)
    {last : Y → K} {ref : X → Y} (next : ∀v,Action ctx (first v) last (ref v))
    (produced : (Hit Q op ∧ Keeps Q (next x)) ∨ Hit Q (next x)) : Hit Q (bind op next) := by
  intro u ok allowed
  have before := (next x).prior allowed
  have good := op.correct u ok before
  change Q ((next (op.eval u).1).eval (op.eval u).2).2
  rw [good.1]
  rcases produced with ⟨head,tail⟩|last
  · exact tail _ good.2 allowed (head _ ok before)
  · exact last _ good.2 allowed

theorem rebased {a b : K} {observe : X → K} {x : X} (same : a=b) (op : Action ctx a observe x)
    (hit : Hit Q op) : Hit Q (rebase same op) := by subst b;exact hit

theorem mapped {start : K} {first : X → K} {x : X} (op : Action ctx start first x) (last : Y → K) (f : X → Y)
    (same : ∀v,last (f v)=first v) (hit : Hit Q op) : Hit Q (map op last f same) := by
  apply sequence
  exact .inl ⟨hit,NativeSoftBodyCallbackInvariant.rebased Q (same x) _ (NativeSoftBodyCallbackInvariant.idle Q _ _)⟩

theorem transferred {start : K} {observe : X → K} {x y : X} (op : Action ctx start observe x)
    (eq : Action ctx start observe y=Action ctx start observe x) (same : y=x) (hit : Hit Q op) :
    Hit Q (Eq.mpr eq op) := by subst y;exact hit

variable {A T M U : Type} {ctx : Context (NativeCappedAuxSweep.Log A T g) U}
variable (rule : Step A T g h m) (stable : ∀r bits s,log (rule r bits s).physical=log s)
variable (d : Directory h m) (serve : Service A T g h m M)
variable (visit : ∀i memo s,Action ctx (log s) issued (serve.visit i memo s)) (P : U → Prop)

def Wins (e : Call A T M g h m) := Hit P (visit e.index e.memo e.before)

theorem hot (i : Fin (m+1)) (memo : M) (a : Acc A T g h m M)
    (hit : Wins serve visit P ⟨i,memo,a.state⟩) :
    Hit P (NativeCappedAuxSweep.hot serve visit i memo a) := mapped _ _ _ _ _ hit

theorem scan (n : Nat) (r : Range h) (a : Acc A T g h m M)
    (kept : ∀e∈NativeCappedCallTrace.scan rule d serve n r a, Safe serve visit P e)
    (found : ∃e∈NativeCappedCallTrace.scan rule d serve n r a,Wins serve visit P e) :
    Hit P (NativeCappedAuxSweep.scan rule stable d serve visit n r a) := by
  induction n generalizing r a with
  | zero => simp [NativeCappedCallTrace.scan] at found
  | succ n ih =>
    cases chosen : (rule r a.opened a.state).pivot with
    | none => simp [NativeCappedCallTrace.scan,chosen] at found
    | some pivot =>
      let child := d.bounds.get pivot.index
      let out := rule r a.opened a.state
      let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let head := if e : r.first.val<child.first.val then NativeCappedSweep.scan rule d serve n (NativeColdIntervals.left r child e) next else next
      let mid := NativeColdOrder.hot serve pivot.index (serve.first pivot) head
      let before := if e : r.first.val<child.first.val then NativeCappedCallTrace.scan rule d serve n (NativeColdIntervals.left r child e) next else []
      let after := if e : child.last.val<r.last.val then NativeCappedCallTrace.scan rule d serve n (NativeColdIntervals.right r child e) mid else []
      let pivotCall : Call A T M g h m := ⟨pivot.index,serve.first pivot,head.state⟩
      have shape : NativeCappedCallTrace.scan rule d serve (n+1) r a=before++pivotCall::after := by
        simp only [NativeCappedCallTrace.scan,chosen];rfl
      rw [shape] at kept found
      have beforeSafe : ∀e∈before,Safe serve visit P e := fun e h => kept e (List.mem_append_left _ h)
      have afterSafe : ∀e∈after,Safe serve visit P e := fun e h => kept e (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      unfold NativeCappedAuxSweep.scan
      simp only [optSome chosen,elimProof]
      apply transferred
      · simp only [NativeCappedSweep.scan,chosen]
      apply rebased
      apply sequence
      obtain ⟨e,where_,hit⟩ := found
      rcases List.mem_append.mp where_ with first | more
      · left
        constructor
        · apply sequence
          left
          constructor
          · split
            · rename_i lower
              apply transferred
              · simp only [dite_eq_left lower]
              apply ih
              · simpa only [before,child,dite_eq_left lower] using beforeSafe
              · exact ⟨e,by simpa only [before,child,dite_eq_left lower] using first,hit⟩
            · rename_i lower
              simp only [before,child,dite_eq_right lower,List.not_mem_nil] at first
          · exact NativeSoftBodyCallbackInvariant.hot _ _ _ _ _ _ (kept _ (List.mem_append_right _ List.mem_cons_self))
        · split
          · rename_i upper
            apply NativeSoftBodyCallbackInvariant.transferred
            · simp only [dite_eq_left upper]
            apply NativeSoftBodyCallbackInvariant.scan
            simpa only [after,child,dite_eq_left upper] using afterSafe
          · rename_i upper
            apply NativeSoftBodyCallbackInvariant.transferred
            · simp only [dite_eq_right upper]
            exact fun _ _ _ held => held
      · rcases List.mem_cons.mp more with rfl|last
        · left
          constructor
          · apply sequence
            exact .inr (hot _ _ _ _ _ _ hit)
          · split
            · rename_i upper
              apply NativeSoftBodyCallbackInvariant.transferred
              · simp only [dite_eq_left upper]
              apply NativeSoftBodyCallbackInvariant.scan
              simpa only [after,child,dite_eq_left upper] using afterSafe
            · rename_i upper
              apply NativeSoftBodyCallbackInvariant.transferred
              · simp only [dite_eq_right upper]
              exact fun _ _ _ held => held
        · right
          split
          · rename_i upper
            apply transferred
            · simp only [dite_eq_left upper]
            apply ih
            · simpa only [after,child,dite_eq_left upper] using afterSafe
            · exact ⟨e,by simpa only [after,child,dite_eq_left upper] using last,hit⟩
          · rename_i upper
            simp only [after,child,dite_eq_right upper,List.not_mem_nil] at last

theorem sweep (items : List (Item M h m)) (a : Acc A T g h m M)
    (kept : ∀e∈NativeCappedCallTrace.sweep rule d serve items a,Safe serve visit P e)
    (found : ∃e∈NativeCappedCallTrace.sweep rule d serve items a,Wins serve visit P e) :
    Hit P (NativeCappedAuxSweep.sweep rule stable d serve visit items a) := by
  induction items generalizing a with
  | nil => simp [NativeCappedCallTrace.sweep] at found
  | cons item tail ih =>
    obtain ⟨e,listed,hit⟩ := found
    cases item with
    | cold r =>
      apply sequence
      rcases List.mem_append.mp listed with first|later
      · left;constructor
        · apply scan
          · exact fun e mem => kept e (List.mem_append_left _ mem)
          · exact ⟨e,first,hit⟩
        · apply NativeSoftBodyCallbackInvariant.sweep
          exact fun e mem => kept e (List.mem_append_right _ mem)
      · right;apply ih
        · exact fun e mem => kept e (List.mem_append_right _ mem)
        · exact ⟨e,later,hit⟩
    | hot i memo =>
      apply sequence
      rcases List.mem_cons.mp listed with rfl|later
      · left;constructor
        · exact hot _ _ _ _ _ _ hit
        · apply NativeSoftBodyCallbackInvariant.sweep
          exact fun e mem => kept e (List.mem_cons_of_mem _ mem)
      · right;apply ih
        · exact fun e mem => kept e (List.mem_cons_of_mem _ mem)
        · exact ⟨e,later,hit⟩

end UndirectedSSSP.NativeSoftBodyCallbackTrigger
