import NativeOrdinaryAtomRetirements

/-! The actual exterior schedule never closes an opened child bit, including when visiting another packet or when a continued child retires. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryStickyMasks
open NativeOrdinaryWorldSweep (Driver Acc scan sweep hot)
open NativeOrdinaryWorldProbes (Valid)
open NativeColdIntervals (Range)
open NativeColdOrder (Item)
variable {A S M : Type} {h k : Nat}

def Extends (u v : Vector Bool (k+1)) := ∀i,u.get i=true → v.get i=true

private theorem compose {a b c : Vector Bool (k+1)} (l : Extends a b) (r : Extends b c) : Extends a c :=
  fun i h => r i (l i h)

variable (d : Driver A S M h k) (valid : Valid d)

include valid in
theorem scanned (fuel : Nat) (r : Range h) (s : Acc S M h k) : Extends s.opened (scan d fuel r s).opened := by
  induction fuel generalizing r s with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    let out := d.probe r s.opened s.state
    have bits := valid.flags r s.opened s.state
    change (match out.2.2 with | none => out.2.1=s.opened | some p => s.opened.get p.index=false ∧
      out.2.1=NativeGapRelease.mark s.opened p.index) at bits
    cases result : out.2.2 with
    | none =>
      rw [result] at bits
      simp only [scan,show (d.probe r s.opened s.state).2.2=none from result]
      change Extends _ out.2.1
      rw [bits]
      exact fun _ h => h
    | some p =>
      rw [result] at bits
      let c := d.child.bounds.get p.index
      let next := {s with state:=out.1,opened:=out.2.1,probes:=s.probes+1,starts:=s.starts+1}
      have first : Extends s.opened next.opened := by
        intro i prior
        change out.2.1.get i=true
        rw [bits.2,NativeCappedMarks.get]
        split <;> first | rfl | exact prior
      let left := if b : r.first.val<c.first.val then scan d fuel (NativeColdIntervals.left r c b) next else next
      have earlier : Extends next.opened left.opened := by
        dsimp only [left]
        split
        · exact ih _ _
        · exact fun _ h => h
      let mid := hot d p.index (d.start p) left
      have middle : Extends s.opened mid.opened := compose first earlier
      simp only [scan,show (d.probe r s.opened s.state).2.2=some p from result]
      change Extends _ (if b : c.last.val<r.last.val then scan d fuel (NativeColdIntervals.right r c b) mid else mid).opened
      split
      · exact compose middle (ih _ mid)
      · exact middle

include valid in
theorem swept (xs : List (Item M h k)) (s : Acc S M h k) : Extends s.opened (sweep d xs s).opened := by
  induction xs generalizing s with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    cases x with
    | hot i m => exact ih (hot d i m s)
    | cold r => exact compose (scanned d valid _ r s) (ih _)

open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (offsets entry registered)
open NativeOrdinaryDistributedSweep (Cache Shared Memo)
open NativeOrdinaryOutputAgenda (Runtime)
open NativeOrdinaryOriginalBook (Book)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {n m b : Nat} (P : Input n m b)
local notation "A_" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "tasks" => NativeOrdinaryOutputAgenda.plans P
local notation "go" => NativeOrdinaryOutputAgenda.visit P tasks (offsets P)
local notation "world" => Shared P × Book P

theorem tick (i : I) (j : Nat) (cache : Cache P (entry P i) (registered P i)) (w : world) :
    Extends cache.opened (((NativeOrdinaryOutputSweep.compile P (entry P i) (registered P i)).tick j cache w).1.opened) := by
  let r := entry P i
  let ok := registered P i
  let d := NativeOrdinaryOutputSweep.driver P r ok j
  have physical := NativeOrdinaryDistributedProbeLedger.valid P r ok j
  have good : Valid d := ⟨fun area bits st p hit => physical.position area bits st.1 p hit,fun area bits st => physical.flags area bits st.1⟩
  exact swept d good cache.items ⟨w,cache.opened,[],0,0,0,0⟩

theorem visit (k : I) (a : A_) (slot : Nat) (s : Runtime P) :
    Extends (s.caches.read k).opened ((go a slot s).caches.read k).opened := by
  unfold NativeOrdinaryOutputAgenda.visit
  split
  next yes =>
    let i : I := ⟨slot,yes⟩
    by_cases eq : i=k
    · subst k
      dsimp only
      rw [NativeOrdinaryWorldBanks.written,show (tasks).read i=NativeOrdinaryOutputSweep.compile P (entry P i) (registered P i) from NativeOrdinaryWorldBanks.prepared _ i]
      exact tick P i _ _ _
    · dsimp only
      rw [NativeOrdinaryWorldBanks.other _ i k _ eq]
      exact fun _ h => h
  next => exact fun _ h => h

theorem later (k : I) (xs : List (A_×Nat)) (s : Runtime P) :
    Extends (s.caches.read k).opened ((xs.foldl (fun st z => go z.1 z.2 st) s).caches.read k).opened := by
  induction xs generalizing s with
  | nil => exact fun _ h => h
  | cons x xs ih => exact compose (visit P k x.1 x.2 s) (ih _)

end UndirectedSSSP.NativeOrdinaryStickyMasks
