import NativeCappedRecursiveCredit
import NativeCappedCallTrace

/-! Transfers in a single native residual scan. Taking a new pivot
withdraws its own fixed subtree allowance. A warm call spends its saved
balance. The earlier siblings' key decreases lower every other
resident's balance. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeCappedCallDebit
open NativeColdOrder (Acc Item Service hot)
open NativeCappedCallTrace (Call)
open NativeColdPhysical (State)
open NativeCappedRecursiveCredit (dormant active)
open NativeColdPivot (Directory)
open NativeColdIntervals (Range)
open NativeCappedSweep (Step)
variable {A T M : Type} {tree : MarkTree.Tree ℝ} {h m : Nat}

def Lower (s t : (State A T tree h)) := ∀a,t.store.machine.key a≤s.store.machine.key a
theorem Lower.refl (s : (State A T tree h)) : Lower s s := fun _ => le_rfl
theorem Lower.next {s t u : (State A T tree h)} (a : Lower s t) (b : Lower t u) : Lower s u := fun x => (b x).trans (a x)

variable (limit : Fin (m+1) → ℝ) (value : M → (State A T tree h) → ℝ)
variable (cost : (Call A T M tree h m) → ℝ)
def purse (a : (Acc A T tree h m M)) := dormant limit a.opened+active (fun memo => value memo a.state) a.reverse
def bill (hits : List (Call A T M tree h m)) := (hits.map cost).sum
def pending (memo : Option M) (s : (State A T tree h)) : ℝ := (memo.map (fun x => value x s)).getD 0
structure Transfer (a b : (Acc A T tree h m M)) (calls : List (Call A T M tree h m)) (extra : ℝ) : Prop where
  prices : Lower a.state b.state
  cash : bill cost calls+purse limit value b≤purse limit value a+extra

variable (serve : Service A T tree h m M)
def Paid (e : (Call A T M tree h m)) := let out := serve.visit e.index e.memo e.before
  cost e + pending value out.2 out.1 ≤ value e.memo e.before
def All (xs : List (Call A T M tree h m)) := ∀e∈xs,Paid value cost serve e

include limit value cost in
theorem stay (a : (Acc A T tree h m M)) : Transfer limit value cost a a [] 0 :=
  ⟨.refl _,by simp [bill]⟩

theorem join {a b c : (Acc A T tree h m M)} {xs ys : List (Call A T M tree h m)} {u v : ℝ}
    (x : Transfer limit value cost a b xs u) (y : Transfer limit value cost b c ys v) :
    Transfer limit value cost a c (xs++ys) (u+v) := by
  refine ⟨x.prices.next y.prices,?_⟩
  have same : bill cost (xs++ys)=bill cost xs+bill cost ys := by simp [bill]
  rw [same]
  linarith [x.cash,y.cash]

variable (monotone_ : ∀memo {s t:(State A T tree h)},Lower s t→value memo t≤value memo s)
variable (drop : ∀i memo (s:(State A T tree h)),Lower s (serve.visit i memo s).1)

include monotone_ drop in
theorem one (i : Fin (m+1)) (memo : M) (a : (Acc A T tree h m M)) (due : Paid value cost serve ⟨i,memo,a.state⟩) :
    Transfer limit value cost a (hot serve i memo a) [⟨i,memo,a.state⟩] (value memo a.state) := by
  let out := serve.visit i memo a.state
  have le := drop i memo a.state
  have held := NativeCappedRecursiveCredit.active_mono _ _ (fun x => monotone_ x le) a.reverse
  change cost ⟨i,memo,a.state⟩+pending value out.2 out.1≤value memo a.state at due
  have total : active (fun x => value x out.1) (hot serve i memo a).reverse =
      pending value out.2 out.1 + active (fun x => value x out.1) a.reverse := by
    change active _ (match out.2 with | none => _ | some _ => _)=_
    cases out.2 <;> simp [pending,active]
  refine ⟨le,?_⟩
  change bill cost [_]+(dormant limit a.opened+active (fun x => value x out.1) (hot serve i memo a).reverse)≤_
  simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,total,purse]
  linarith

variable (step : Step A T tree h m) (d : Directory h m)
variable (flags : ∀r tags s,NativeCappedMarks.Flags tags (step r tags s))
variable (lower : ∀r tags s,Lower s (step r tags s).physical)
variable (birth : ∀p (s:(State A T tree h)),value (serve.first p) s≤limit p.index)
include monotone_ drop flags lower birth
theorem scan (n : Nat) (r : Range h) (a : (Acc A T tree h m M))
    (paid : All value cost serve (NativeCappedCallTrace.scan step d serve n r a)) :
    Transfer limit value cost a (NativeCappedSweep.scan step d serve n r a) (NativeCappedCallTrace.scan step d serve n r a) 0 := by
  induction n generalizing r a with
  | zero => exact ⟨.refl _,by simp [NativeCappedCallTrace.scan,NativeCappedSweep.scan,bill,purse,active]⟩
  | succ n ih =>
    let out := step r a.opened a.state
    have move : Lower a.state out.physical := lower r a.opened a.state
    have held := NativeCappedRecursiveCredit.active_mono _ _ (fun x => monotone_ x move) a.reverse
    have mark : NativeCappedMarks.Flags a.opened out := flags ..
    cases chosen : out.pivot with
    | none =>
      have same : out.opened=a.opened := by simpa only [NativeCappedMarks.Flags,chosen] using mark
      simp only [NativeCappedCallTrace.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=none from chosen]
      refine ⟨move,?_⟩
      change bill cost []+(dormant limit out.opened + active (fun x => value x out.physical) (.cold r::a.reverse))≤purse limit value a+0
      simp only [same,bill,List.map_nil,List.sum_nil,zero_add,add_zero,purse]
      exact add_le_add_right (by simpa [active] using held) _
    | some p =>
      let child := d.bounds.get p.index
      let open_ : (Acc A T tree h m M) := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let left := if e : r.first.val<child.first.val then NativeCappedSweep.scan step d serve n (NativeColdIntervals.left r child e) open_ else open_
      let leftCalls := if e : r.first.val<child.first.val then NativeCappedCallTrace.scan step d serve n (NativeColdIntervals.left r child e) open_ else []
      let e : (Call A T M tree h m) := ⟨p.index,serve.first p,left.state⟩
      let mid := hot serve p.index (serve.first p) left
      let final_ := if e : child.last.val<r.last.val then NativeCappedSweep.scan step d serve n (NativeColdIntervals.right r child e) mid else mid
      let tail := if e : child.last.val<r.last.val then NativeCappedCallTrace.scan step d serve n (NativeColdIntervals.right r child e) mid else []
      have hits : NativeCappedCallTrace.scan step d serve (n+1) r a=leftCalls++e::tail := by
        simp only [NativeCappedCallTrace.scan,show (step r a.opened a.state).pivot=some p from chosen];rfl
      have last : NativeCappedSweep.scan step d serve (n+1) r a=final_ := by
        simp only [NativeCappedSweep.scan,show (step r a.opened a.state).pivot=some p from chosen];rfl
      rw [hits] at paid
      obtain ⟨unused,marked⟩ : a.opened.get p.index=false ∧ out.opened=NativeGapRelease.mark a.opened p.index := by simpa only [NativeCappedMarks.Flags,chosen] using mark
      have bit := NativeCappedRecursiveCredit.use limit a.opened p.index unused
      have finance : purse limit value open_+limit p.index≤purse limit value a := by
        dsimp only [purse,open_]
        rw [marked]
        linarith
      have left_ : Transfer limit value cost open_ left leftCalls 0 := by
        dsimp only [leftCalls,left];split
        · rename_i existsLeft
          apply ih
          exact fun _ found => paid _ (List.mem_append_left _ (by simpa only [leftCalls,dite_eq_left existsLeft] using found))
        · exact stay ..
      have center := one limit value cost serve monotone_ drop p.index (serve.first p) left (paid e (List.mem_append_right _ List.mem_cons_self))
      have right_ : Transfer limit value cost mid final_ tail 0 := by
        dsimp only [tail,final_];split
        · rename_i existsRight
          apply ih
          exact fun _ found => paid _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by simpa only [tail,dite_eq_left existsRight] using found)))
        · exact stay ..
      rw [hits,last]
      refine ⟨((move.next left_.prices).next center.prices).next right_.prices,?_⟩
      have bound := birth p left.state
      have charges : bill cost (leftCalls++e::tail)=bill cost leftCalls+bill cost [e]+bill cost tail := by simp [bill,add_assoc]
      rw [charges]
      have centerCash := center.cash
      change bill cost [e]+purse limit value mid≤purse limit value left+value (serve.first p) left.state at centerCash
      linarith [left_.cash,centerCash,right_.cash]
end UndirectedSSSP.NativeCappedCallDebit
