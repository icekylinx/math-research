import NativeOrdinaryStickyMasks
import NativeOrdinarySeenSamples

/-! Once a child's physical bit is open, every later callback for it loads an
existing hot cell. The produced hot cells all come from visits in this sweep. -/
namespace UndirectedSSSP.NativeOrdinaryResumedOrigins
open NativeOrdinaryWorldSweep (Driver Acc scan sweep hot)
open NativeOrdinaryWorldProbes (Valid)
open NativeOrdinaryWorldContinuations (Backed)
open NativeColdIntervals (Range)
open NativeOrdinaryWorldFunding (unused pending)
open NativeOrdinaryWorldCallBudget (bill kept)
open NativeColdOrder (Item length)
variable {A S M : Type} {h k : Nat}
variable (d : Driver A S M h k) (name : M→Fin (k+1)) (aligned : ∀p,name (d.start p)=p.index)
variable (valid : Valid d) (i : Fin (k+1))

include valid aligned in
theorem no_restart (fuel : Nat) (r : Range h) (s : Acc S M h k) (room : length r≤fuel)
    (opened : s.opened.get i=true) :
    ∀c∈NativeOrdinaryWorldCalls.scan d fuel r s,name c.memo≠i := by
  let rate := fun x : Fin (k+1) => if x=i then 1 else 0
  let price := fun x : M => rate (name x)
  have exact_ := NativeOrdinaryWorldCallBudget.scan d price rate valid
    (fun p => congrArg rate (aligned p)) fuel r s room
  have zero : unused rate s.opened=0 := by
    apply Finset.sum_eq_zero
    intro l _
    by_cases same : l=i
    · subst l;simp [opened]
    · simp [rate,same]
  rw [zero] at exact_
  intro c mem same
  have charge := List.mem_map_of_mem (f:=fun x : NativeOrdinaryWorldCalls.Call S M k => price x.memo) mem
  have cost := List.single_le_sum (fun _ _ => Nat.zero_le _) (price c.memo) charge
  have one : price c.memo=1 := by simp [price,rate,same]
  rw [one] at cost
  change 1≤bill price (NativeOrdinaryWorldCalls.scan d fuel r s) at cost
  omega

include valid aligned in
theorem old (xs : List (Item M h k)) (s : Acc S M h k) (opened : s.opened.get i=true)
    (Q : M→Prop) (cached : Backed (fun m => name m=i→Q m) xs) :
    ∀c∈NativeOrdinaryWorldCalls.sweep d xs s,name c.memo=i→Q c.memo := by
  induction xs generalizing s with
  | nil => intro c mem;cases mem
  | cons x xs ih =>
    have tail : Backed (fun m => name m=i→Q m) xs := fun a m held => cached a m (List.mem_cons_of_mem _ held)
    cases x with
    | hot a m =>
      intro c mem at_
      rcases List.mem_cons.mp mem with same|rest
      · subst c;exact cached a m List.mem_cons_self at_
      · exact ih (hot d a m s) opened tail c rest at_
    | cold r =>
      intro c mem at_
      rcases List.mem_append.mp mem with fresh|rest
      · exact False.elim (no_restart d name aligned valid i (length r) r s le_rfl opened c fresh at_)
      · exact ih (scan d (length r) r s) (NativeOrdinaryStickyMasks.scanned d valid _ r s i opened) tail c rest at_

theorem kept_cells (xs : List (Item M h k)) (s : Acc S M h k) (Q : M→Prop) (initial : s.reverse=[])
    (returns : ∀c∈NativeOrdinaryWorldCalls.sweep d xs s,∀m,(d.visit c.index c.memo c.before).2=some m→Q m) :
    Backed Q (sweep d xs s).reverse := by
  intro l m held
  obtain ⟨c,called,back⟩ := NativeOrdinarySeenSamples.source d xs s initial l m held
  exact returns c called m back

theorem unique {E : Type} (name_ : E→Fin (k+1)) (ls : List E) (a b : E)
    (ma : a∈ls) (mb : b∈ls) (same : name_ a=i) (same' : name_ b=i)
    (one : (ls.map (fun x => if name_ x=i then 1 else 0)).sum≤1) : a=b := by
  let wt := fun x : E => if name_ x=i then 1 else 0
  have positive (z : E) (ys : List E) (mem : z∈ys) (named : name_ z=i) : 1≤(ys.map wt).sum := by
    have have_ := List.single_le_sum (fun _ _ => Nat.zero_le _) (wt z) (List.mem_map_of_mem (f:=wt) mem)
    simpa only [wt,if_pos named] using have_
  induction ls with
  | nil => cases ma
  | cons x xs ih =>
    change wt x+(xs.map wt).sum≤1 at one
    rcases List.mem_cons.mp ma with here|old
    · subst a
      rcases List.mem_cons.mp mb with same_x|tail
      · exact same_x.symm
      · have extra := positive b xs tail same'
        have hx : wt x=1 := if_pos same
        omega
    · rcases List.mem_cons.mp mb with here|tail
      · subst b
        have extra := positive a xs old same
        have hx : wt x=1 := if_pos same'
        omega
      · exact ih old tail (by change (xs.map wt).sum≤1;omega)

end UndirectedSSSP.NativeOrdinaryResumedOrigins
