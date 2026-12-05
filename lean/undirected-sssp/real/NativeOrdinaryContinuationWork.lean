import NativeOrdinaryExteriorHistory
import NativeExteriorOpening

/-! Meter the literal enter/advance calls of an ordinary group on the
piece's posted exterior windows. Cold calls test the current offer.
After its first accepted offer the group keeps its original permanent
cap and cursor. Its emitted frames and setup have a lifetime bound,
including a final closed cell or entirely skipped times. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryContinuationWork
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeClockMachine (Memo Frame Parent Visit enter)
open NativeLocalCursor (Grid Cursor credit)
open NativeOrdinaryExteriorHistory (frame window)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 350000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)

abbrev Event := Nat × Option ℝ

structure Work where
  tests : Nat := 0
  setup : Nat := 0
  probes : Nat := 0
  emitted : Nat := 0

def add (v : Visit w) (later : Work) : Work :=
  ⟨v.tested+later.tests,v.setup+later.setup,v.probes+later.probes,v.frames.length+later.emitted⟩

variable (w : ℝ) (pos : 0<w) (span : ℝ)

def drive : List Event→Option Memo→Work
  | [],_ => {}
  | e::es,m =>
    let next := enter w pos span (.localCell (frame P r saved e.1)) m (fun _ => e.2)
    add next (drive es next.saved)

theorem resumed (es : List Event) (memo : Memo) :
    let grid : Grid := ⟨w,pos,memo.cap⟩
    let visits := NativeLocalCursor.visit grid (es.map (fun e => window P r saved e.1)) memo.next
    let result := drive P r saved w pos span es (some memo)
    result.tests=0 ∧ result.setup=0 ∧ result.probes=visits.probes ∧ result.emitted=visits.emitted := by
  induction es generalizing memo with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons e rest ih =>
    let f := frame P r saved e.1
    let grid : Grid := ⟨w,pos,memo.cap⟩
    let sweep := NativeLocalCursor.resume grid f.slice.lower f.slice.rightCut memo.next
    let next : Memo := {memo with next:=sweep.next}
    obtain ⟨tests,setup,probes,emitted⟩ := ih next
    refine ⟨(Nat.zero_add _).trans tests,(Nat.zero_add _).trans setup,congrArg (sweep.probes+·) probes,?_⟩
    change (sweep.cells.map _).length+(drive P r saved w pos span rest (some next)).emitted=_
    rw [List.length_map,emitted]
    rfl

/-- Compare to the actual cold initialization if the first test wins.
This reuses the same memo as every later call, also in the opening cell. -/
theorem opened (e : Event) (rest : List Event) (z : ℝ) (seen : e.2=some z)
    (hit : NativeSchedule.Contains (frame P r saved e.1).slice.lower (frame P r saved e.1).slice.rightCut z) :
    let p := Parent.localCell (frame P r saved e.1)
    let start := p.start w pos z span
    let m : Memo := ⟨z,start.1,min (z+span) p.cap,some start.1⟩
    let cold := drive P r saved w pos span (e::rest) none
    let warm := drive P r saved w pos span (e::rest) (some m)
    cold.tests=1+warm.tests ∧ cold.setup=start.2+warm.setup ∧ cold.probes=warm.probes ∧ cold.emitted=warm.emitted := by
  let p := Parent.localCell (frame P r saved e.1)
  have inside : p.lo≤z ∧ p.hi.Admits z := hit
  dsimp only [p] at inside
  simp only [drive,enter,seen,ite_eq_left inside,add,NativeClockMachine.advance,Nat.zero_add,and_self]

theorem cold (es : List Event) (ordered : (es.map Prod.fst).Sublist (List.range ticks))
    (wide : w≤(plan).width) (nn : 0≤span) :
    let work := drive P r saved w pos span es none
    work.tests≤es.length ∧ (work.setup:ℝ)*w≤span+3*w ∧
      (work.emitted:ℝ)*w≤2*(span+3*w) ∧ (work.probes:ℝ)*w≤span+3*w+(es.length:ℝ)*w := by
  induction es with
  | nil => exact ⟨le_rfl,by simp [drive];linarith,by simp [drive];linarith,by simp [drive];linarith⟩
  | cons e rest ih =>
    let f := frame P r saved e.1
    let p := Parent.localCell f
    have less : (rest.map Prod.fst).Sublist (List.range ticks) := (List.Sublist.cons _ (List.Sublist.refl _)).trans ordered
    have skipped (empty : enter w pos span p none (fun _ => e.2)=⟨none,[],1,0,0⟩) :
        let work := drive P r saved w pos span (e::rest) none
        work.tests≤(e::rest).length ∧ (work.setup:ℝ)*w≤span+3*w ∧
          (work.emitted:ℝ)*w≤2*(span+3*w) ∧ (work.probes:ℝ)*w≤span+3*w+((e::rest).length:ℝ)*w := by
      obtain ⟨tests,setup,emitted,probes⟩ := ih less
      change (add (enter w pos span p none (fun _ => e.2)) (drive P r saved w pos span rest
        (enter w pos span p none (fun _ => e.2)).saved)).tests≤_ ∧ _
      simp only [empty,drive,show Parent.localCell (frame P r saved e.1)=p from rfl,add,Nat.zero_add,List.length_nil,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact ⟨by omega,setup,emitted,by linarith [pos]⟩
    cases price : e.2 with
    | none => exact skipped (by simp only [enter,price])
    | some z =>
      by_cases fits : p.lo≤z ∧ p.hi.Admits z
      · let start := p.start w pos z span
        let m : Memo := ⟨z,start.1,min (z+span) p.cap,some start.1⟩
        let grid : Grid := ⟨w,pos,m.cap⟩
        let all := e::rest
        obtain ⟨tests,setup,probes,emitted⟩ := opened P r saved w pos span e rest z price fits
        obtain ⟨noTest,noSetup,np,ne⟩ := resumed P r saved w pos span all m
        have extent : grid.cap≤(plan).cap := min_le_right ..
        have kept : NativeCursorAlignment.Stored grid start.1 m.next := by
          intro b eq
          obtain rfl := Option.some.inj eq
          exact ⟨0,by simp⟩
        have covered := NativeOrdinaryExteriorHistory.emitted P r saved grid start.1 extent wide
          (all.map Prod.fst) ordered m.next kept
        simp only [List.map_map,Function.comp_def] at covered
        have checked := (NativeLocalCursor.visits grid (all.map (fun e => window P r saved e.1)) m.next).1
        have probesBound : (drive P r saved w pos span all none).probes≤credit grid m.next+all.length := by
          have num := le_trans (Nat.le_add_right _ _) checked
          rw [List.length_map] at num
          exact (probes.trans np).le.trans num
        have emitBound : (drive P r saved w pos span all none).emitted≤2*credit grid m.next := (emitted.trans ne).le.trans covered
        obtain ⟨_,_,reserve,align⟩ := NativeExteriorOpening.initialized w pos z span nn p fits
        change (credit grid m.next:ℝ)*w≤span+3*w at reserve
        rw [noTest] at tests
        rw [noSetup,Nat.add_zero] at setup
        refine ⟨by simp only [tests,List.length_cons];omega,setup ▸ align,?_,?_⟩
        · have h := mul_le_mul_of_nonneg_right (show ((drive P r saved w pos span all none).emitted:ℝ)≤2*credit grid m.next by exact_mod_cast emitBound) pos.le
          linarith
        · have h := mul_le_mul_of_nonneg_right (show ((drive P r saved w pos span all none).probes:ℝ)≤credit grid m.next+all.length by exact_mod_cast probesBound) pos.le
          rw [add_mul] at h
          exact h.trans (add_le_add_left reserve _)
      · exact skipped (by simp only [enter,price,ite_eq_right fits])

end UndirectedSSSP.NativeOrdinaryContinuationWork
