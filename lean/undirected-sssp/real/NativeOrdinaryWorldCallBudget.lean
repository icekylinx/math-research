import NativeOrdinaryWorldCalls
import NativeOrdinaryWorldFunding

/-! Count calls to any fixed collection of children in one actual shared
sweep. A callback uses a previously hot memo or a freshly marked child.
All recursive left and right scans share the same opening bits. -/
namespace UndirectedSSSP.NativeOrdinaryWorldCallBudget
set_option quotPrecheck false
open NativeOrdinaryWorldSweep (Acc Driver hot)
open NativeOrdinaryWorldProbes (Valid)
open NativeOrdinaryWorldFunding (unused pending)
open NativeOrdinaryWorldCalls (Call)
open NativeColdOrder (Item length)
open NativeColdIntervals (Range)
variable {A S M : Type} {h k : Nat}
variable (d : Driver A S M h k) (weight : M→Nat) (price : Fin (k+1)→Nat) (valid : Valid d)
  (opened : ∀p,weight (d.start p)=price p.index)
def bill (xs : List (Call S M k)) := (xs.map (fun x => weight x.memo)).sum
local notation "sc" => NativeOrdinaryWorldCalls.scan d
local notation "run" => NativeOrdinaryWorldSweep.scan d
local notation "B" => bill (S:=S) (k:=k) weight
local notation "credit" => unused price

private theorem join (xs ys : List (Call S M k)) : B (xs++ys)=B xs+B ys := by simp [bill]
def kept (spare : M→Nat) (c : Call S M k) := ((d.visit c.index c.memo c.before).2.map spare).getD 0
local notation "holds" => pending weight
local notation "afterBill" => fun xs : List (Call S M k) => (xs.map (kept d weight)).sum

private theorem hot_saved (i : Fin (k+1)) (m : M) (s : Acc S M h k) :
    holds (hot d i m s).reverse=holds s.reverse+kept d weight ⟨i,m,s.state⟩ := by
  cases eq : (d.visit i m s.state).2 with
  | none => simp [hot,pending,kept,eq]
  | some next => simp [hot,pending,kept,eq,Nat.add_comm]

theorem scan_saved (fuel : Nat) (r : Range h) (s : Acc S M h k) :
    holds (run fuel r s).reverse=holds s.reverse+afterBill (sc fuel r s) := by
  induction fuel generalizing r s with
  | zero => simp [NativeOrdinaryWorldSweep.scan,NativeOrdinaryWorldCalls.scan,pending]
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    cases seen : out.2.2 with
    | none => simp [NativeOrdinaryWorldCalls.scan,NativeOrdinaryWorldSweep.scan,show (d.probe r s.opened s.state).2.2=none from seen,pending]
    | some p =>
      let c := d.child.bounds.get p.index
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let left := if b : r.first.val<c.first.val then sc fuel (NativeColdIntervals.left r c b) start else []
      let head := if b : r.first.val<c.first.val then run fuel (NativeColdIntervals.left r c b) start else start
      let mid := hot d p.index (d.start p) head
      have before : holds head.reverse=holds s.reverse+afterBill left := by
        dsimp only [left,head];split
        · exact ih _ start
        · simp [start]
      have mid_ : holds mid.reverse=holds head.reverse+kept d weight ⟨p.index,d.start p,head.state⟩ :=
        hot_saved d weight _ _ _
      simp only [NativeOrdinaryWorldCalls.scan,NativeOrdinaryWorldSweep.scan,show (d.probe r s.opened s.state).2.2=some p from seen]
      change holds (if b : c.last.val<r.last.val then run fuel (NativeColdIntervals.right r c b) mid else mid).reverse=
        holds s.reverse+afterBill (left++⟨p.index,d.start p,head.state⟩::(if b : c.last.val<r.last.val then sc fuel (NativeColdIntervals.right r c b) mid else []))
      dsimp only
      split
      · rw [ih _ mid,mid_,before,List.map_append,List.sum_append,List.map_cons,List.sum_cons];simp only [Nat.add_assoc]
      · rw [mid_,before,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton];simp only [Nat.add_assoc]

theorem sweep_saved (xs : List (Item M h k)) (s : Acc S M h k) :
    holds (NativeOrdinaryWorldSweep.sweep d xs s).reverse=holds s.reverse+afterBill (NativeOrdinaryWorldCalls.sweep d xs s) := by
  induction xs generalizing s with
  | nil => simp [NativeOrdinaryWorldSweep.sweep,NativeOrdinaryWorldCalls.sweep]
  | cons x xs ih =>
    cases x with
    | cold r => simp only [NativeOrdinaryWorldSweep.sweep,NativeOrdinaryWorldCalls.sweep,ih,scan_saved,List.map_append,List.sum_append,Nat.add_assoc]
    | hot i m => simp only [NativeOrdinaryWorldSweep.sweep,NativeOrdinaryWorldCalls.sweep,ih,hot_saved,List.map_cons,List.sum_cons,Nat.add_assoc]

include valid opened in
theorem scan (fuel : Nat) (r : Range h) (s : Acc S M h k) (room : length r≤fuel) :
    B (sc fuel r s)+credit (run fuel r s).opened=credit s.opened := by
  induction fuel generalizing r s with
  | zero => unfold length at room;omega
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    have mark := valid.flags r s.opened s.state
    change (match out.2.2 with | none => out.2.1=s.opened | some p => s.opened.get p.index=false ∧
      out.2.1=NativeGapRelease.mark s.opened p.index) at mark
    cases seen : out.2.2 with
    | none =>
      rw [seen] at mark
      simp only [NativeOrdinaryWorldCalls.scan,NativeOrdinaryWorldSweep.scan,show (d.probe r s.opened s.state).2.2=none from seen]
      change 0+credit out.2.1=_
      rw [mark,Nat.zero_add]
    | some p =>
      rw [seen] at mark
      have paid := NativeOrdinaryWorldFunding.charged price s.opened p.index mark.1
      rw [←mark.2] at paid
      let c := d.child.bounds.get p.index
      have parts := NativeColdOrder.excludes r c (valid.position r s.opened s.state p seen)
      let start := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let left := if b : r.first.val<c.first.val then sc fuel (NativeColdIntervals.left r c b) start else []
      let head := if b : r.first.val<c.first.val then run fuel (NativeColdIntervals.left r c b) start else start
      let mid := hot d p.index (d.start p) head
      have before : B left+credit head.opened=credit out.2.1 := by
        dsimp only [left,head];split
        · rename_i small;exact ih _ start (by have := parts.1 small;omega)
        · exact Nat.zero_add _
      have bank_ : credit mid.opened=credit head.opened := rfl
      have cost := opened p
      simp only [NativeOrdinaryWorldCalls.scan,NativeOrdinaryWorldSweep.scan,show (d.probe r s.opened s.state).2.2=some p from seen]
      change B (left++⟨p.index,d.start p,head.state⟩::(if b : c.last.val<r.last.val then sc fuel (NativeColdIntervals.right r c b) mid else []))+
        credit (if b : c.last.val<r.last.val then run fuel (NativeColdIntervals.right r c b) mid else mid).opened=_
      split
      · rename_i small
        have after := ih (NativeColdIntervals.right r c small) mid (by have := parts.2 small;omega)
        rw [join]
        change B left+(weight (d.start p)+B (sc fuel (NativeColdIntervals.right r c small) mid))+_=_
        omega
      · rw [join]
        change B left+(weight (d.start p)+0)+credit mid.opened=_
        omega

include valid opened in
theorem sweep (xs : List (Item M h k)) (s : Acc S M h k) :
    B (NativeOrdinaryWorldCalls.sweep d xs s)+credit (NativeOrdinaryWorldSweep.sweep d xs s).opened=
      pending weight xs+credit s.opened := by
  induction xs generalizing s with
  | nil => simp [NativeOrdinaryWorldCalls.sweep,NativeOrdinaryWorldSweep.sweep,pending,bill]
  | cons x xs ih =>
    cases x with
    | cold r =>
      let head := run (length r) r s
      have one := scan d weight price valid opened (length r) r s le_rfl
      have next := ih head
      simp only [NativeOrdinaryWorldCalls.sweep,NativeOrdinaryWorldSweep.sweep,join]
      change B (sc (length r) r s)+B (NativeOrdinaryWorldCalls.sweep d xs head)+credit (NativeOrdinaryWorldSweep.sweep d xs head).opened=
        (0+pending weight xs)+credit s.opened
      change B (sc (length r) r s)+credit head.opened=_ at one
      omega
    | hot i m =>
      let next := hot d i m s
      have all_ := ih next
      change (weight m+B (NativeOrdinaryWorldCalls.sweep d xs next))+credit (NativeOrdinaryWorldSweep.sweep d xs next).opened=
        (weight m+pending weight xs)+credit s.opened
      have eq : next.opened=s.opened := rfl
      rw [eq] at all_
      omega

include valid opened in
/-- Charge measured work on this exact callback trace, keeping the remaining
allowance only on memo cells still live after the shared sweep. -/
theorem spent (cost : Call S M k→Nat) (funded : ∀c,cost c+kept d weight c≤weight c.memo)
    (xs : List (Item M h k)) (s : Acc S M h k) :
    let stop := NativeOrdinaryWorldSweep.sweep d xs s
    let calls := NativeOrdinaryWorldCalls.sweep d xs s
    (calls.map cost).sum+credit stop.opened+holds stop.reverse≤credit s.opened+holds s.reverse+holds xs := by
  let calls := NativeOrdinaryWorldCalls.sweep d xs s
  let stop := NativeOrdinaryWorldSweep.sweep d xs s
  have paid (ls : List (Call S M k)) : (ls.map cost).sum+afterBill ls≤B ls := by
    induction ls with
    | nil => exact le_rfl
    | cons c ls ih =>
      have one := funded c
      change (cost c+(ls.map cost).sum)+(kept d weight c+afterBill ls)≤weight c.memo+B ls
      omega
  have had := sweep d weight price valid opened xs s
  have kept_ := sweep_saved d weight xs s
  have sum_ := paid calls
  change B calls+credit stop.opened=holds xs+credit s.opened at had
  change holds stop.reverse=holds s.reverse+afterBill calls at kept_
  change (calls.map cost).sum+credit stop.opened+holds stop.reverse≤_
  omega

end UndirectedSSSP.NativeOrdinaryWorldCallBudget
