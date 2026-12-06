import NativeCappedCallDebit

/-! In a full ordered frame the debit for every hot record comes
from its incoming list slot. The output list uses reverse accumulation
and therefore preserves the sum of remaining balances. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeCappedListDebit
open NativeColdOrder (Acc Service Item hot)
open NativeCappedCallTrace (Call)
open NativeColdPhysical (State)
open NativeCappedRecursiveCredit (dormant active)
open NativeColdPivot (Directory)
open NativeCappedSweep (Step)
open NativeCappedCallDebit (Transfer All Lower purse bill)
variable {A T M : Type} {tree : MarkTree.Tree ℝ} {h m : Nat}
variable (limit : Fin (m+1) → ℝ) (value : M → State A T tree h → ℝ) (cost : Call A T M tree h m → ℝ)
variable (serve : Service A T tree h m M)
variable (decrease : ∀memo {s t},Lower s t→value memo t≤value memo s)
variable (drop : ∀i memo s,Lower s (serve.visit i memo s).1)
variable (step : Step A T tree h m) (d : Directory h m)
variable (flags : ∀r tags s,NativeCappedMarks.Flags tags (step r tags s))
variable (lower : ∀r tags s,Lower s (step r tags s).physical)
variable (birth : ∀p s,value (serve.first p) s≤limit p.index)
include decrease drop flags lower birth

theorem sweep (items : List (Item M h m)) (a : Acc A T tree h m M)
    (paid : All value cost serve (NativeCappedCallTrace.sweep step d serve items a)) :
    Transfer limit value cost a (NativeCappedSweep.sweep step d serve items a)
      (NativeCappedCallTrace.sweep step d serve items a) (active (fun x => value x a.state) items) := by
  induction items generalizing a with
  | nil => exact NativeCappedCallDebit.stay ..
  | cons x xs ih =>
    cases x with
    | cold r =>
      let seen := NativeCappedCallTrace.scan step d serve (NativeColdOrder.length r) r a
      let mid := NativeCappedSweep.scan step d serve (NativeColdOrder.length r) r a
      let tail := NativeCappedCallTrace.sweep step d serve xs mid
      change All value cost serve (seen++tail) at paid
      have first := NativeCappedCallDebit.scan limit value cost serve decrease drop step d flags lower birth (NativeColdOrder.length r) r a
        (fun e mem => paid e (List.mem_append_left _ mem))
      have rest := ih mid (fun e mem => paid e (List.mem_append_right _ mem))
      have whole := NativeCappedCallDebit.join limit value cost first rest
      have cheap := NativeCappedRecursiveCredit.active_mono _ _ (fun x => decrease x first.prices) xs
      refine ⟨whole.prices,?_⟩
      change bill cost (seen++tail)+purse limit value _≤_+active _ (.cold r::xs)
      rw [show active (fun x => value x a.state) (.cold r::xs)=active (fun x => value x a.state) xs by simp [active]]
      exact whole.cash.trans (add_le_add_right ((zero_add _).le.trans cheap) _)
    | hot i memo =>
      let mid := hot serve i memo a
      let e : Call A T M tree h m := ⟨i,memo,a.state⟩
      let tail := NativeCappedCallTrace.sweep step d serve xs mid
      change All value cost serve (e::tail) at paid
      have first := NativeCappedCallDebit.one limit value cost serve decrease drop i memo a (paid _ List.mem_cons_self)
      have rest := ih mid (fun e mem => paid e (List.mem_cons_of_mem _ mem))
      have whole := NativeCappedCallDebit.join limit value cost first rest
      have cheap := NativeCappedRecursiveCredit.active_mono _ _ (fun x => decrease x first.prices) xs
      refine ⟨whole.prices,?_⟩
      change bill cost (e::tail)+purse limit value _≤_+active _ (.hot i memo::xs)
      change _≤purse limit value a+(value memo a.state+active (fun x => value x a.state) xs)
      exact whole.cash.trans (add_le_add_right (add_le_add_right cheap _) _)

theorem frame (xs : List (Item M h m)) (tags : Vector Bool (m+1)) (s : State A T tree h)
    (paid : All value cost serve (NativeCappedCallTrace.frame step d serve xs tags s)) :
    let out := NativeCappedSweep.frame step d serve xs tags s
    Lower s out.1.state ∧ bill cost (NativeCappedCallTrace.frame step d serve xs tags s)+
      (dormant limit out.1.opened+active (fun memo => value memo out.1.state) out.2)≤
      dormant limit tags+active (fun memo => value memo s) xs := by
  let start : Acc A T tree h m M := ⟨s,tags,[],0,0,0,0⟩
  let out := NativeCappedSweep.sweep step d serve xs start
  have bound := sweep limit value cost serve decrease drop step d flags lower birth xs start paid
  refine ⟨bound.prices,?_⟩
  have flip : active (fun memo => value memo out.state) out.reverse.reverse=active (fun memo => value memo out.state) out.reverse := by simp [active]
  have start_ : purse limit value start=dormant limit tags := by simp [purse,start,active]
  change bill cost _+(dormant limit out.opened+active (fun x => value x out.state) out.reverse.reverse)≤_
  rw [flip]
  exact bound.cash.trans (by rw [start_])

end UndirectedSSSP.NativeCappedListDebit
