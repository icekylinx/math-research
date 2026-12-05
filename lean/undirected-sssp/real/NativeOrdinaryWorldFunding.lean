import NativeOrdinaryWorldProbes

/-! Each physical child can transfer its unused exterior-row allowance
between its cold opening and its last warm continuation. Retirement may
discard unused credit. Every mailbox delivery is charged even if the
child producing it retires in the same callback. -/
namespace UndirectedSSSP.NativeOrdinaryWorldFunding
open scoped BigOperators
open NativeOrdinaryWorldSweep (Acc Driver scan sweep hot)
open NativeOrdinaryWorldProbes (Valid)
open NativeColdOrder (Item length)
open NativeColdIntervals (Range)
variable {A S M : Type} {h k : Nat}

def pending (spare : M→Nat) (xs : List (Item M h k)) :=
  (xs.map fun x => match x with | .cold _ => 0 | .hot _ m => spare m).sum

def unused (budget : Fin (k+1)→Nat) (bits : Vector Bool (k+1)) :=
  ∑i,if bits.get i then 0 else budget i

theorem charged (budget : Fin (k+1)→Nat) (bits : Vector Bool (k+1)) (i : Fin (k+1)) (off : bits.get i=false) :
    unused budget (NativeGapRelease.mark bits i)+budget i=unused budget bits := by
  let count := fun (v : Vector Bool (k+1)) (a : Fin (k+1)) => if v.get a then 0 else budget a
  have left := Finset.sum_erase_add (Finset.univ : Finset (Fin (k+1))) (count bits) (Finset.mem_univ i)
  have right := Finset.sum_erase_add (Finset.univ : Finset (Fin (k+1))) (count (NativeGapRelease.mark bits i)) (Finset.mem_univ i)
  have eq := Finset.sum_congr (s₁:=Finset.univ.erase i) (s₂:=Finset.univ.erase i) rfl
    (f:=count (NativeGapRelease.mark bits i)) (g:=count bits)
    (fun x mem => by
      have ne : i.val≠x.val := fun h => (Finset.mem_erase.mp mem).1 (Fin.ext h.symm)
      have read : (NativeGapRelease.mark bits i).get x=bits.get x := Vector.getElem_set_ne i.isLt x.isLt ne
      simp only [count,read])
  change (∑a,count (NativeGapRelease.mark bits i) a)+budget i=∑a,count bits a
  rw [←right,←left,eq]
  change bits[i.val]=false at off
  simp [count,NativeGapRelease.mark,Vector.get,off]

structure Funds (d : Driver A S M h k) (delivered : S→Nat) (budget : Fin (k+1)→Nat) (spare : M→Nat) : Prop where
  probe : ∀r flags s,delivered (d.probe r flags s).1=delivered s
  openAt : ∀p,spare (d.start p)≤budget p.index
  callback : ∀i m s,let (st,next) := d.visit i m s
    delivered st+(next.map spare).getD 0≤delivered s+spare m

variable (d : Driver A S M h k) (delivered : S→Nat) (budget : Fin (k+1)→Nat) (spare : M→Nat)
def balance (s : Acc S M h k) := delivered s.state+unused budget s.opened+pending spare s.reverse
local notation "B" => balance delivered budget spare
variable (valid : Valid d) (funds : Funds d delivered budget spare)

include funds in
theorem warm (i : Fin (k+1)) (m : M) (s : Acc S M h k) :
    B (hot d i m s)≤B s+spare m := by
  have pay := funds.callback i m s.state
  change delivered (d.visit i m s.state).1+((d.visit i m s.state).2.map spare).getD 0≤delivered s.state+spare m at pay
  cases eq : (d.visit i m s.state).2 with
  | none => simp only [balance,hot,eq,Option.map_none,Option.getD_none,Nat.add_zero] at pay ⊢;omega
  | some v => simp only [balance,hot,eq,Option.map_some,Option.getD_some,pending,List.map_cons,List.sum_cons] at pay ⊢;omega

include valid funds in
theorem within (fuel : Nat) (r : Range h) (s : Acc S M h k) (enough : length r≤fuel) :
    B (scan d fuel r s)≤B s := by
  induction fuel generalizing r s with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    have fee : delivered out.1=delivered s.state := funds.probe _ _ _
    have flag := valid.flags r s.opened s.state
    change (match out.2.2 with | none => out.2.1=s.opened | some p => s.opened.get p.index=false ∧
      out.2.1=NativeGapRelease.mark s.opened p.index) at flag
    cases chosen : out.2.2 with
    | none =>
      rw [chosen] at flag
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from chosen]
      change delivered out.1+unused budget out.2.1+(0+pending spare s.reverse)≤B s
      simp only [fee,flag,zero_add,balance,le_refl]
    | some p =>
      rw [chosen] at flag
      have saved := charged budget s.opened p.index flag.1
      let part := d.child.bounds.get p.index
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      have credit : B start+spare (d.start p)≤B s := by
        have left := funds.openAt p
        change (delivered out.1+unused budget out.2.1+pending spare s.reverse)+_≤_
        rw [fee,flag.2]
        unfold balance
        omega
      have sub := NativeColdOrder.excludes r part (valid.position r s.opened s.state p chosen)
      let left := if before : r.first.val<part.first.val then scan d fuel (NativeColdIntervals.left r part before) start else start
      have lower : B left≤B start := by
        dsimp only [left];split
        · rename_i before;exact ih _ _ (by have := sub.1 before;omega)
        · exact le_rfl
      let mid := hot d p.index (d.start p) left
      have middle := (warm d delivered budget spare funds p.index (d.start p) left).trans
        ((Nat.add_le_add_right lower _).trans credit)
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from chosen]
      split
      · rename_i later
        exact (ih (NativeColdIntervals.right r part later) mid (by have := sub.2 later;omega)).trans middle
      · exact middle

include valid funds in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) : B (sweep d xs s)≤B s+pending spare xs := by
  induction xs generalizing s with
  | nil => exact Nat.le_add_right _ _
  | cons x xs ih =>
    cases x with
    | cold r =>
      have scanned := within d delivered budget spare valid funds (length r) r s le_rfl
      exact (ih (scan d (length r) r s)).trans ((Nat.add_le_add_right scanned _).trans_eq (by simp [pending]))
    | hot i m =>
      have called := warm d delivered budget spare funds i m s
      exact (ih (hot d i m s)).trans ((Nat.add_le_add_right called _).trans_eq (by simp [pending,Nat.add_assoc]))

end UndirectedSSSP.NativeOrdinaryWorldFunding
