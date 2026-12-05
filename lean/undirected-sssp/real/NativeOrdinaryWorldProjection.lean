import NativeOrdinaryWorldCalls

/-! Project one real interleaved sweep onto a single piece bank. Matching
the physical probe and each callback in its observed call list suffices to
recover all final counters, opened flags and residual intervals. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWorldProjection
open NativeOrdinaryWorldSweep (Driver Acc scan sweep hot)
open NativeOrdinaryWorldCalls (Call)
open NativeColdIntervals (Range)
open NativeColdOrder (Item)
variable {A S U M : Type} {h k : Nat} (d : Driver A S M h k) (view : S→U)
variable (probe : Range h→Vector Bool (k+1)→U→U × Vector Bool (k+1) × Option (NativeColdPivot.Pivot A h k))
  (visit : Fin (k+1)→M→U→U × Option M)
def target : Driver A U M h k := ⟨d.child,probe,d.start,visit⟩
def project (s : Acc S M h k) : Acc U M h k := ⟨view s.state,s.opened,s.reverse,s.probes,s.starts,s.served,s.exhausted⟩
def Match (c : Call S M k) := visit c.index c.memo (view c.before)=
  Prod.map view id (d.visit c.index c.memo c.before)
local notation "D" => target d probe visit
local notation "maps" => project (M:=M) (h:=h) (k:=k) view
local notation "ok" => Match d view visit

private theorem hot_ (i : Fin (k+1)) (m : M) (s : Acc S M h k) (fits : ok ⟨i,m,s.state⟩) :
    maps (hot d i m s)=hot D i m (maps s) := by
  unfold Match at fits
  simp only [hot,project,target]
  change visit i m (view s.state)=_ at fits
  rw [fits];rfl

variable (correct : ∀r tags s,probe r tags (view s)=Prod.map view id (d.probe r tags s))
include correct in
theorem scan_ (fuel : Nat) (r : Range h) (s : Acc S M h k)
    (match_ : ∀c∈NativeOrdinaryWorldCalls.scan d fuel r s,ok c) :
    maps (scan d fuel r s)=scan D fuel r (maps s) := by
  induction fuel generalizing r s with
  | zero => rfl
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    have tested : probe r s.opened (view s.state)=(view out.1,out.2) := correct r s.opened s.state
    cases hit : out.2.2 with
    | none =>
      simp only [scan,project,target,tested,show (d.probe r s.opened s.state).2.2=none from hit,hit]
      rfl
    | some p =>
      let child := d.child.bounds.get p.index
      let opened := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let left := if b : r.first.val<child.first.val then scan d fuel (NativeColdIntervals.left r child b) opened else opened
      let mid := hot d p.index (d.start p) left
      let lower := if b : r.first.val<child.first.val then NativeOrdinaryWorldCalls.scan d fuel (NativeColdIntervals.left r child b) opened else []
      let upper := if b : child.last.val<r.last.val then NativeOrdinaryWorldCalls.scan d fuel (NativeColdIntervals.right r child b) mid else []
      have all : ∀c∈lower++⟨p.index,d.start p,left.state⟩::upper,ok c := by
        simpa only [NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=some p from hit] using match_
      have before : maps left=(if b : r.first.val<child.first.val then scan D fuel (NativeColdIntervals.left r child b) (maps opened) else maps opened) := by
        unfold left
        split
        · rename_i b
          apply ih
          intro c hc
          exact all c (List.mem_append_left _ (show c∈lower by simpa only [lower,dite_eq_left b] using hc))
        · rfl
      have call := hot_ d view probe visit p.index (d.start p) left (all _ (List.mem_append_right _ List.mem_cons_self))
      change maps mid=_ at call
      simp only [scan,project,target,tested,show (d.probe r s.opened s.state).2.2=some p from hit,hit]
      change maps (if b : child.last.val<r.last.val then scan d fuel (NativeColdIntervals.right r child b) mid else mid)=
        (if b : child.last.val<r.last.val then scan D fuel (NativeColdIntervals.right r child b)
          (hot D p.index (d.start p) (if b : r.first.val<child.first.val then scan D fuel (NativeColdIntervals.left r child b) (maps opened) else maps opened))
        else hot D p.index (d.start p) (if b : r.first.val<child.first.val then scan D fuel (NativeColdIntervals.left r child b) (maps opened) else maps opened))
      rw [←before,←call]
      split
      · rename_i b
        apply ih
        intro c hc
        exact all c (List.mem_append_right _ (List.mem_cons_of_mem _ (show c∈upper by simpa only [upper,dite_eq_left b] using hc)))
      · rfl

include correct in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) (agrees : ∀c∈NativeOrdinaryWorldCalls.sweep d xs s,ok c) :
    maps (sweep d xs s)=sweep D xs (maps s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | cold r =>
      have first := scan_ d view probe visit correct (NativeColdOrder.length r) r s (fun c hc => agrees c (List.mem_append_left _ hc))
      simp only [sweep,←first]
      exact ih _ (fun c hc => agrees c (List.mem_append_right _ hc))
    | hot i m =>
      have first := hot_ d view probe visit i m s (agrees _ List.mem_cons_self)
      simp only [sweep,←first]
      exact ih _ (fun c hc => agrees c (List.mem_cons_of_mem _ hc))

end UndirectedSSSP.NativeOrdinaryWorldProjection
