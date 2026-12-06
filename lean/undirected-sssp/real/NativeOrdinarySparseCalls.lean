import NativeOrdinaryAgendaTickets
import NativeCappedCallTrace

/-! A sparse exterior sweep consumes each input memo once. It puts a
returned child memo into the next sweep's list, after servicing that
child. The invariant applies to every actual call, including calls that
retire and therefore leave no memo in the output. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinarySparseCalls
open NativeColdPhysical (State)
open NativeColdOrder (Acc Item Service hot)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeCappedCallTrace (Call)
open NativeCappedSweep (Step)
variable {A T M : Type} {t : MarkTree.Tree ℝ} {h k : Nat}
variable (step : Step A T t h k) (d : Directory h k) (serve : Service A T t h k M)
variable (before after_ : Fin (k+1)→M→Prop)
variable (calls : Call A T M t h k→Prop)

def Stored (before : Fin (k+1)→M→Prop) (items : List (Item M h k)) := ∀i v,.hot i v∈items→before i v

def Licensed := (∀p,before p.index (serve.first p)) ∧
  ∀i mem s,before i mem → calls ⟨i,mem,s⟩ ∧ ∀v,(serve.visit i mem s).2=some v → after_ i v

private theorem push (i : Fin (k+1)) (mem : M) (a : Acc A T t h k M)
    (keep : ∀v,(serve.visit i mem a.state).2=some v→after_ i v) (ok : Stored after_ a.reverse) :
    Stored after_ (hot serve i mem a).reverse := by
  intro j v seen
  change Item.hot j v∈(match (serve.visit i mem a.state).2 with | none => a.reverse | some u => .hot i u::a.reverse) at seen
  cases out : (serve.visit i mem a.state).2 with
  | none => rw [out] at seen;exact ok j v seen
  | some z =>
    rw [out] at seen
    rcases List.mem_cons.mp seen with hit|old
    · cases hit;exact keep _ out
    · exact ok j v old

variable (law : Licensed serve before after_ calls)
include law

private theorem scan (fuel : Nat) (r : Range h) (a : Acc A T t h k M) (ok : Stored after_ a.reverse) :
    Stored after_ (NativeCappedSweep.scan step d serve fuel r a).reverse ∧
      ∀e∈NativeCappedCallTrace.scan step d serve fuel r a,calls e := by
  induction fuel generalizing r a with
  | zero =>
    exact ⟨fun i v got => ok i v ((List.mem_cons.mp got).resolve_left (by simp)),by simp [NativeCappedCallTrace.scan]⟩
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases picked : out.pivot with
    | none =>
      simp only [NativeCappedSweep.scan,NativeCappedCallTrace.scan,show (step r a.opened a.state).pivot=none from picked]
      exact ⟨fun i v got => ok i v ((List.mem_cons.mp got).resolve_left (by simp)),by simp⟩
    | some p =>
      let next := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let sub := d.bounds.get p.index
      let left := if H : r.first.val<sub.first.val then NativeCappedSweep.scan step d serve fuel (NativeColdIntervals.left r sub H) next else next
      let pre := if H : r.first.val<sub.first.val then NativeCappedCallTrace.scan step d serve fuel (NativeColdIntervals.left r sub H) next else []
      have head : Stored after_ left.reverse ∧ ∀e∈pre,calls e := by
        dsimp only [left,pre];split
        · exact ih _ _ ok
        · exact ⟨ok,by simp⟩
      have child := law.2 p.index (serve.first p) left.state (law.1 p)
      let mid := hot serve p.index (serve.first p) left
      have middle : Stored after_ mid.reverse := push serve after_ _ _ _ child.2 head.1
      simp only [NativeCappedSweep.scan,NativeCappedCallTrace.scan,show (step r a.opened a.state).pivot=some p from picked]
      change Stored after_ (if H : sub.last.val<r.last.val then NativeCappedSweep.scan step d serve fuel (NativeColdIntervals.right r sub H) mid else mid).reverse ∧
        ∀e∈pre++⟨p.index,serve.first p,left.state⟩::(if H : sub.last.val<r.last.val then NativeCappedCallTrace.scan step d serve fuel (NativeColdIntervals.right r sub H) mid else []),calls e
      split
      · rename_i H
        obtain ⟨rest,last⟩ := ih (NativeColdIntervals.right r sub H) mid middle
        exact ⟨rest,fun e held => (List.mem_append.mp held).elim (head.2 e)
          (fun got => (List.mem_cons.mp got).elim (fun eq => eq ▸ child.1) (last e))⟩
      · exact ⟨middle,fun e held => (List.mem_append.mp held).elim (head.2 e)
          (fun got => (List.mem_singleton.mp got) ▸ child.1)⟩

theorem sweep (items : List (Item M h k)) (a : Acc A T t h k M) (incoming : Stored before items)
    (ok : Stored after_ a.reverse) : Stored after_ (NativeCappedSweep.sweep step d serve items a).reverse ∧
      ∀e∈NativeCappedCallTrace.sweep step d serve items a,calls e := by
  induction items generalizing a with
  | nil => exact ⟨ok,by simp [NativeCappedCallTrace.sweep]⟩
  | cons z zs ih =>
    have tail : Stored before zs := fun i v got => incoming i v (List.mem_cons_of_mem z got)
    cases z with
    | cold r =>
      obtain ⟨added,first⟩ := scan step d serve before after_ calls law (NativeColdOrder.length r) r a ok
      obtain ⟨done_,rest⟩ := ih _ tail added
      exact ⟨done_,fun e held => (List.mem_append.mp held).elim (first e) (rest e)⟩
    | hot i mem =>
      obtain ⟨seen,ret⟩ := law.2 i mem a.state (incoming i mem List.mem_cons_self)
      obtain ⟨done_,rest⟩ := ih _ tail (push serve after_ _ _ _ ret ok)
      exact ⟨done_,fun e held => (List.mem_cons.mp held).elim (fun eq => eq ▸ seen) (rest e)⟩

theorem frame (items : List (Item M h k)) (bits : Vector Bool (k+1)) (s : State A T t h)
    (incoming : Stored before items) :
    Stored after_ (NativeCappedSweep.frame step d serve items bits s).2 ∧
    ∀e∈NativeCappedCallTrace.frame step d serve items bits s,calls e := by
  obtain ⟨ok,seen⟩ := sweep step d serve before after_ calls law items ⟨s,bits,[],0,0,0,0⟩ incoming (by intro _ _ h;cases h)
  exact ⟨fun i v held => ok i v (List.mem_reverse.mp held),seen⟩

end UndirectedSSSP.NativeOrdinarySparseCalls
