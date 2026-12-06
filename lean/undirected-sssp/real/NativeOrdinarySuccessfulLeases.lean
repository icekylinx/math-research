import NativeOrdinaryMissLeases
import NativeOrdinaryWorldCalls

/-! A callback's cold start uses the exact split span of its own successful
query. The left scan can change the world before that callback runs. -/
namespace UndirectedSSSP.NativeOrdinarySuccessfulLeases
open NativeOrdinaryWorldSweep (Driver Acc hot scan)
open NativeColdOrder (Item length)
open NativeColdIntervals (Range Within)
open NativeCappedPartitionStep (Idle)
open NativeCappedFenceSweep (Protect Following area)
open NativeSplitBlocks (Index)
open NativeOrdinaryMissLeases (Laws)
variable {A S M : Type} {h k : Nat} (d : Driver A S M h k)
variable {zone : Range h} {B : S→(Index h→Prop)→Prop} {W : S→Prop}
variable (law : Laws d zone B W) (Q : M→Prop)

def Admitted := ∀r bits w mask,Within zone r→W w→B w mask→Idle mask r→
  ∀p,(d.probe r bits w).2.2=some p→Q (d.start p)

def Run (lo hi : Nat) (mask : Index h→Prop) (s : Acc S M h k)
    (calls : List (NativeOrdinaryWorldCalls.Call S M k)) : Prop :=
  ∃next,B s.state next ∧ Protect lo hi mask next ∧ W s.state ∧ ∀c∈calls,Q c.memo

private theorem quiet (lo hi : Nat) (mask : Index h→Prop) (s : Acc S M h k)
    (bank : B s.state mask) (ok : W s.state) : Run (B:=B) (W:=W) Q lo hi mask s [] :=
  ⟨mask,bank,fun _ _ z => z,ok,fun _ h => by cases h⟩

include law in
theorem scanned (admit : Admitted d (zone:=zone) (B:=B) (W:=W) Q)
    (fuel : Nat) (r : Range h) (s : Acc S M h k) (mask : Index h→Prop)
    (enough : length r≤fuel) (inside : Within zone r) (bank : B s.state mask) (live : Idle mask r)
    (ok : W s.state) :
    Run (B:=B) (W:=W) Q r.first.val (r.last.val+1) mask (scan d fuel r s)
      (NativeOrdinaryWorldCalls.scan d fuel r s) := by
  induction fuel generalizing r s mask with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    obtain ⟨world,formed⟩ := law.probe r s.opened s.state mask inside ok bank
    change B out.1 (NativeColdPivot.mask mask d.child out.2.2) at formed
    cases hit : out.2.2 with
    | none =>
      rw [hit] at formed
      simp only [scan,NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=none from hit]
      exact ⟨mask,formed,fun _ _ z => z,world,fun _ z => by cases z⟩
    | some p =>
      have paid := admit r s.opened s.state mask inside ok bank live p hit
      rw [hit] at formed
      let c := d.child.bounds.get p.index
      let next := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let split_ := NativeColdIntervals.after mask c
      have fit := law.valid.position r s.opened s.state p hit
      have small := NativeColdOrder.excludes r c fit
      let early := if lt : r.first.val<c.first.val then scan d fuel (NativeColdIntervals.left r c lt) next else next
      let leftCalls := if lt : r.first.val<c.first.val then NativeOrdinaryWorldCalls.scan d fuel (NativeColdIntervals.left r c lt) next else []
      have left : Run (B:=B) (W:=W) Q r.first.val c.first.val split_ early leftCalls := by
        dsimp only [early,leftCalls]
        by_cases lt : r.first.val<c.first.val
        · simp only [dif_pos lt]
          let a := NativeColdIntervals.left r c lt
          have edge : a.last.val+1=c.first.val := by change c.first.val-1+1=c.first.val;omega
          rw [←edge]
          exact ih a next split_ (Nat.le_of_lt_succ ((small.1 lt).trans_le enough))
            (NativeOrdinaryScopedSweep.left zone inside fit lt) formed (NativeColdIntervals.before r c live fit lt) world
        · simp only [dif_neg lt]
          exact quiet Q _ _ _ _ formed world
      obtain ⟨cm,readyL,protectL,knownL,calledL⟩ := left
      let mid := hot d p.index (d.start p) early
      obtain ⟨knownM,readyM⟩ := law.visit p.index (d.start p) early.state cm knownL readyL
      let late := if lt : c.last.val<r.last.val then scan d fuel (NativeColdIntervals.right r c lt) mid else mid
      let rightCalls := if lt : c.last.val<r.last.val then NativeOrdinaryWorldCalls.scan d fuel (NativeColdIntervals.right r c lt) mid else []
      have right : Run (B:=B) (W:=W) Q (c.last.val+1) (r.last.val+1) cm late rightCalls := by
        dsimp only [late,rightCalls]
        by_cases lt : c.last.val<r.last.val
        · simp only [dif_pos lt]
          let a := NativeColdIntervals.right r c lt
          have idle : Idle cm a := protectL a (.inr (c.ordered.trans (Nat.le_succ _))) (NativeColdIntervals.later r c live fit lt)
          exact ih a mid cm (Nat.le_of_lt_succ ((small.2 lt).trans_le enough))
            (NativeOrdinaryScopedSweep.right zone inside fit lt) readyM idle knownM
        · simp only [dif_neg lt]
          exact quiet Q _ _ _ _ readyM knownM
      obtain ⟨last,ready,protectR,knownR,calledR⟩ := right
      simp only [scan,NativeOrdinaryWorldCalls.scan,show (d.probe r s.opened s.state).2.2=some p from hit]
      refine ⟨last,ready,?_,knownR,?_⟩
      · intro q out_ original
        rcases out_ with earlier|later
        · have base := NativeColdIntervals.outside q c original (.inl (earlier.trans_le fit.1))
          exact protectR q (.inl (earlier.trans_le (fit.1.trans (c.ordered.trans (Nat.le_succ _))))) (protectL q (.inl earlier) base)
        · have upper := Nat.succ_le_succ fit.2
          have base := NativeColdIntervals.outside q c original (.inr (upper.trans later))
          exact protectR q (.inr later) (protectL q (.inr (c.ordered.trans ((Nat.le_succ _).trans (upper.trans later)))) base)
      · intro call held
        rcases List.mem_append.mp held with l|rest
        · exact calledL _ l
        · rcases List.mem_cons.mp rest with eq|r_
          · subst call;exact paid
          · exact calledR _ r_

include law in
theorem swept (admit : Admitted d (zone:=zone) (B:=B) (W:=W) Q)
    (xs : List (Item M h k)) (s : Acc S M h k) (mask : Index h→Prop)
    (sorted : xs.Pairwise (fun x y => Following (area d.child x) (area d.child y)))
    (bounds : ∀x∈xs,Within zone (area d.child x))
    (leases : ∀r,Item.cold r∈xs→Idle mask r) (bank : B s.state mask) (ok : W s.state)
    (warm : ∀i m,Item.hot i m∈xs→Q m) : ∀c∈NativeOrdinaryWorldCalls.sweep d xs s,Q c.memo := by
  induction xs generalizing s mask with
  | nil => intro c mem;cases mem
  | cons x xs ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sorted
    have bounded (z : Item M h k) (mem : z∈xs) := bounds z (List.mem_cons_of_mem x mem)
    have saved (i : Fin (k+1)) (m : M) (mem : Item.hot i m∈xs) := warm i m (List.mem_cons_of_mem x mem)
    cases x with
    | hot i m =>
      obtain ⟨known,ready⟩ := law.visit i m s.state mask ok bank
      intro c mem
      rcases List.mem_cons.mp mem with eq|tail
      · subst c;exact warm i m List.mem_cons_self
      · exact ih (hot d i m s) mask later bounded (fun r mem => leases r (List.mem_cons_of_mem _ mem)) ready known saved c tail
    | cold r =>
      obtain ⟨next,ready,keep,known,called⟩ := scanned d law Q admit (length r) r s mask le_rfl
        (bounds _ List.mem_cons_self) bank (leases _ List.mem_cons_self) ok
      intro c mem
      rcases List.mem_append.mp mem with here|tail
      · exact called _ here
      · apply ih _ next later bounded _ ready known saved c tail
        intro q held
        exact keep q (.inr (first _ held)) (leases q (List.mem_cons_of_mem _ held))

end UndirectedSSSP.NativeOrdinarySuccessfulLeases
