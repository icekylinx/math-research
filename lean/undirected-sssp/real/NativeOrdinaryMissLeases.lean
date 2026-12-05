import NativeOrdinaryColdMiss
import NativeOrdinaryScopedSweep
import NativeCappedFenceSweep

/-! A failed probe certificate contains the split mask at the very same
intermediate world, together with the pre-query tags and all persistent
world facts. The certificate survives both residual scans and callbacks. -/
namespace UndirectedSSSP.NativeOrdinaryMissLeases
open NativeOrdinaryWorldSweep (Driver Acc hot scan sweep)
open NativeOrdinaryWorldProbes (Valid)
open NativeColdOrder (Item length)
open NativeColdIntervals (Range Within)
open NativeCappedPartitionStep (Idle)
open NativeCappedFenceSweep (Protect Inside Following area)
open NativeSplitBlocks (Index)
variable {A S M : Type} {h k : Nat} (d : Driver A S M h k)
variable (zone : Range h) (B : S→(Index h→Prop)→Prop) (W : S→Prop)

structure Known (s : Acc S M h k) : Prop where
  world : W s.state
  misses : ∀r,Item.cold r∈s.reverse → ∃w bits mask,W w ∧ B w mask ∧ Idle mask r ∧
    (d.probe r bits w).2.2=none ∧ ∀i,bits.get i=true → s.opened.get i=true

structure Laws : Prop where
  valid : Valid d
  probe : ∀r bits w mask,Within zone r→W w→B w mask→
    let out := d.probe r bits w
    W out.1 ∧ B out.1 (NativeColdPivot.mask mask d.child out.2.2)
  visit : ∀i m w mask,W w→B w mask→W (d.visit i m w).1 ∧ B (d.visit i m w).1 mask

variable {zone B W}
variable (law : Laws d zone B W)
local notation "ok" => Known d B W
include law in
private theorem warmed (i : Fin (k+1)) (m : M) (s : Acc S M h k) (mask : Index h→Prop)
    (bank : B s.state mask) (old : ok s) :
    B (hot d i m s).state mask ∧ ok (hot d i m s) := by
  obtain ⟨world,formed⟩ := law.visit i m s.state mask old.world bank
  refine ⟨formed,world,?_⟩
  intro r mem
  apply old.misses r
  change Item.cold r∈(match (d.visit i m s.state).2 with | none => s.reverse | some v => .hot i v::s.reverse) at mem
  split at mem
  · exact mem
  · exact (List.mem_cons.mp mem).resolve_left (by intro eq;cases eq)

def Run (B : S→(Index h→Prop)→Prop) (W : S→Prop) (lo hi : Nat) (mask : Index h→Prop) (t : Acc S M h k) :=
  ∃next,B t.state next ∧ Protect lo hi mask next ∧ Known d B W t

private theorem stay (lo hi : Nat) (mask : Index h→Prop) (s : Acc S M h k) (bank : B s.state mask)
    (old : ok s) : Run d B W lo hi mask s := ⟨mask,bank,fun _ _ z => z,old⟩

include law in
theorem scanned (fuel : Nat) (r : Range h) (s : Acc S M h k) (mask : Index h→Prop)
    (enough : length r≤fuel) (inside : Within zone r) (bank : B s.state mask) (live : Idle mask r)
    (old : ok s) : Run d B W r.first.val (r.last.val+1) mask (scan d fuel r s) := by
  induction fuel generalizing r s mask with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    obtain ⟨world,formed⟩ := law.probe r s.opened s.state mask inside old.world bank
    have bits := law.valid.flags r s.opened s.state
    change B out.1 (NativeColdPivot.mask mask d.child out.2.2) at formed
    change (match out.2.2 with | none => out.2.1=s.opened | some p => s.opened.get p.index=false ∧
      out.2.1=NativeGapRelease.mark s.opened p.index) at bits
    cases hit : out.2.2 with
    | none =>
      rw [hit] at bits formed
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from hit]
      refine ⟨mask,formed,fun _ _ h => h,world,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with eq|past
      · obtain rfl := Item.cold.inj eq
        exact ⟨s.state,s.opened,mask,old.world,bank,live,hit,fun i used => by
          change out.2.1.get i=true;rw [bits];exact used⟩
      · obtain ⟨w,t,b,yes,ok_,range,failed,ext⟩ := old.misses _ past
        exact ⟨w,t,b,yes,ok_,range,failed,fun i used => by change out.2.1.get i=true;rw [bits];exact ext i used⟩
    | some p =>
      rw [hit] at bits formed
      let c := d.child.bounds.get p.index
      let next := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      let split_ := NativeColdIntervals.after mask c
      have fit := law.valid.position r s.opened s.state p hit
      have small := NativeColdOrder.excludes r c fit
      have current : ok next := by
        refine ⟨world,?_⟩
        intro q hq
        obtain ⟨w,t,b,yes,ok_,range,failed,ext⟩ := old.misses _ hq
        refine ⟨w,t,b,yes,ok_,range,failed,?_⟩
        intro i used
        change out.2.1.get i=true
        rw [bits.2,NativeCappedMarks.get]
        split
        · rfl
        · exact ext _ used
      let early := if lt : r.first.val<c.first.val then scan d fuel (NativeColdIntervals.left r c lt) next else next
      have left : Run d B W r.first.val c.first.val split_ early := by
        dsimp only [early];split
        · rename_i lt
          let a := NativeColdIntervals.left r c lt
          have edge : a.last.val+1=c.first.val := by change c.first.val-1+1=c.first.val;omega
          rw [←edge]
          exact ih a next split_ (Nat.le_of_lt_succ ((small.1 lt).trans_le enough))
            (NativeOrdinaryScopedSweep.left zone inside fit lt) formed (NativeColdIntervals.before r c live fit lt) current
        · exact stay d _ _ _ _ formed current
      obtain ⟨cm,readyL,protectL,knownL⟩ := left
      let mid := hot d p.index (d.start p) early
      obtain ⟨readyM,knownM⟩ := warmed d law p.index (d.start p) early cm readyL knownL
      let late := if lt : c.last.val<r.last.val then scan d fuel (NativeColdIntervals.right r c lt) mid else mid
      have right : Run d B W (c.last.val+1) (r.last.val+1) cm late := by
        dsimp only [late];split
        · rename_i lt
          let a := NativeColdIntervals.right r c lt
          have idle : Idle cm a := protectL a (.inr (c.ordered.trans (Nat.le_succ _)))
            (NativeColdIntervals.later r c live fit lt)
          exact ih a mid cm (Nat.le_of_lt_succ ((small.2 lt).trans_le enough))
            (NativeOrdinaryScopedSweep.right zone inside fit lt) readyM idle knownM
        · exact stay d _ _ _ _ readyM knownM
      obtain ⟨last,ready,protectR,knownR⟩ := right
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from hit]
      refine ⟨last,ready,?_,knownR⟩
      intro q out_ original
      rcases out_ with earlier|later
      · have base := NativeColdIntervals.outside q c original (.inl (earlier.trans_le fit.1))
        exact protectR q (.inl (earlier.trans_le (fit.1.trans (c.ordered.trans (Nat.le_succ _))))) (protectL q (.inl earlier) base)
      · have upper := Nat.succ_le_succ fit.2
        have base := NativeColdIntervals.outside q c original (.inr (upper.trans later))
        exact protectR q (.inr later) (protectL q (.inr (c.ordered.trans ((Nat.le_succ _).trans (upper.trans later)))) base)

include law in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) (mask : Index h→Prop)
    (sorted : xs.Pairwise (fun x y => Following (area d.child x) (area d.child y)))
    (bounds : ∀x∈xs,Within zone (area d.child x))
    (leases : ∀r,Item.cold r∈xs→Idle mask r) (bank : B s.state mask) (old : ok s) :
    Known d B W (sweep d xs s) := by
  induction xs generalizing s mask with
  | nil => exact old
  | cons x xs ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp sorted
    have bounded (p : Item M h k) (mem : p∈xs) := bounds p (List.mem_cons_of_mem x mem)
    cases x with
    | hot i m =>
      obtain ⟨ready,kept⟩ := warmed d law i m s mask bank old
      exact ih (hot d i m s) mask later bounded (fun r mem => leases r (List.mem_cons_of_mem _ mem)) ready kept
    | cold r =>
      obtain ⟨next,ready,keep,known_⟩ := scanned d law (length r) r s mask le_rfl (bounds _ List.mem_cons_self) bank
        (leases _ List.mem_cons_self) old
      apply ih _ next later bounded _ ready known_
      intro q mem
      exact keep q (.inr (first _ mem)) (leases q (List.mem_cons_of_mem _ mem))

end UndirectedSSSP.NativeOrdinaryMissLeases
