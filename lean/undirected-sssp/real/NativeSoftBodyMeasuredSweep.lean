import NativeSoftBodyAuxCharges

/-! Lift child debits through the physical left remainder, pivot and
right remainder, using the exact intermediate state and saved memo. -/
noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeSoftBodyMeasuredSweep
open NativeCappedAuxSweep (Action Context Log log issued)
open NativeSoftBodyMeasuredFrames (carrying)
open NativeSoftBodyAuxCharges (Pays bindAt rebase)
open NativeColdPhysical (State)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeColdOrder (Acc Item Service)
open NativeCappedCallTrace (Call)
variable {A T M U : Type} {ctx : Context (Log A T tree) U}
variable (step : NativeCappedSweep.Step A T tree h m)
  (stable : ∀r bits s,log (step r bits s).physical=log s)
  (d : Directory h m) (serve : Service A T tree h m M)
  (visit : ∀i memo s,Action (carrying ctx) (log s) issued (serve.visit i memo s))
  (charge : Call A T M tree h m→Nat)
  (child : ∀i memo s,Pays (visit i memo s) (charge ⟨i,memo,s⟩))

private theorem amount {K U X : Type} {c : Context K U} {k : K} {see : X→K} {x : X}
    {op : Action (carrying c) k see x} {d e : Nat} (paid : Pays op d) (same : d=e) : Pays op e := same ▸ paid

private theorem target {K U X : Type} {c : Context K U} {k : K} {see : X→K} {x y : X}
    (op : Action (carrying c) k see x) (eq : x=y) {d : Nat} (paid : Pays op d) :
    Pays (NativeCappedAuxSweep.retarget op eq) d := by
  intro u n good allow
  exact paid u n good (eq.symm ▸ allow)

include child in
theorem hot (i : Fin (m+1)) (memo : M) (a : Acc A T tree h m M) :
    Pays (NativeCappedAuxSweep.hot serve visit i memo a) (charge ⟨i,memo,a.state⟩) :=
  NativeSoftBodyAuxCharges.map _ _ _ _ (child i memo a.state)

local notation "scan" => NativeCappedAuxSweep.scan step stable d serve visit
local notation "labels" => NativeCappedCallTrace.scan step d serve

include child in
theorem scanPaid (fuel : Nat) (r : Range h) (a : Acc A T tree h m M) :
    Pays (scan fuel r a) (((labels fuel r a).map charge).sum) := by
  induction fuel generalizing r a with
  | zero => exact NativeSoftBodyAuxCharges.pure _ _
  | succ fuel ih =>
    cases found : (step r a.opened a.state).pivot with
    | none =>
      simp only [NativeCappedAuxSweep.scan,NativeCappedAuxSweep.dispatch_none found,NativeCappedCallTrace.scan,found,List.map_nil,List.sum_nil]
      apply target
      apply rebase
      exact NativeSoftBodyAuxCharges.pure _ _
    | some p =>
      let part := d.bounds.get p.index
      let out := step r a.opened a.state
      let opened := {a with state:=out.physical, opened:=out.opened, probes:=a.probes+1, starts:=a.starts+1}
      let refHead := if e : r.first.val<part.first.val then
        NativeCappedSweep.scan step d serve fuel (NativeColdIntervals.left r part e) opened else opened
      let refMiddle := NativeColdOrder.hot serve p.index (serve.first p) refHead
      let leftCost := if e : r.first.val<part.first.val then
        ((labels fuel (NativeColdIntervals.left r part e) opened).map charge).sum else 0
      let pivotCost := charge ⟨p.index,serve.first p,refHead.state⟩
      let rightCost := if e : part.last.val<r.last.val then
        ((labels fuel (NativeColdIntervals.right r part e) refMiddle).map charge).sum else 0
      by_cases left : r.first.val<part.first.val <;> by_cases right : part.last.val<r.last.val
      all_goals
        dsimp only [part] at left right
        simp only [NativeCappedAuxSweep.scan,NativeCappedAuxSweep.dispatch_some found,NativeCappedCallTrace.scan,found,
          left,right,dite_true,dite_false,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
        apply target
        refine amount (rebase _ _ (bindAt (d:=leftCost+pivotCost) (e:=rightCost) _ _
          (bindAt (d:=leftCost) (e:=pivotCost) _ _ (target _ _ ?_) ?_) (target _ _ ?_))) ?_
        · simp only [leftCost,part,left,dite_true,dite_false]
          first | exact ih _ _ | exact NativeSoftBodyAuxCharges.pure _ _
        · simp only [pivotCost,refHead,part,left,dite_true,dite_false]
          exact hot serve visit charge child _ _ _
        · simp only [rightCost,refMiddle,refHead,part,left,right,dite_true,dite_false]
          first | exact ih _ _ | exact NativeSoftBodyAuxCharges.pure _ _
        · simp only [leftCost,pivotCost,rightCost,refMiddle,refHead,opened,out,part,left,right,
            dite_true,dite_false,Nat.add_assoc,Nat.zero_add,Nat.add_zero]

local notation "sweep" => NativeCappedAuxSweep.sweep step stable d serve visit
local notation "calls" => NativeCappedCallTrace.sweep step d serve

include child in
theorem swept (xs : List (Item M h m)) (a : Acc A T tree h m M) :
    Pays (sweep xs a) (((calls xs a).map charge).sum) := by
  induction xs generalizing a with
  | nil => exact NativeSoftBodyAuxCharges.pure _ _
  | cons x xs ih =>
    cases x with
    | cold r =>
      simp only [NativeCappedAuxSweep.sweep,NativeCappedCallTrace.sweep,List.map_append,List.sum_append]
      exact bindAt _ _ (scanPaid step stable d serve visit charge child _ r a) (ih _)
    | hot i memo =>
      simp only [NativeCappedAuxSweep.sweep,NativeCappedCallTrace.sweep,List.map_cons,List.sum_cons]
      exact bindAt _ _ (hot serve visit charge child i memo a) (ih _)

end UndirectedSSSP.NativeSoftBodyMeasuredSweep
