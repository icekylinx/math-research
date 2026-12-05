import NativeSoftBodyReplayOffers

/-! Cross-root state along the physical forest. The calendar and the native
book share the actual inbox. The delivery counter increases by the measured
arrival difference of that inbox before starting the next root. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyReplayRuntime
open scoped NNReal
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyReplayCalendar (stock Earlier)
open NativeSoftBodyGrowingAccounts (Residual)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)

structure State (n b r : Nat) where
  retained : NativeSoftBodyGrowingAccounts.State n b
  index : NativeSoftBodyReplayOffers.Index n r
  delivered : Nat

def initial (r : Nat) (s : Carry n b) : State n b r :=
  ⟨NativeSoftBodyGrowingAccounts.blank s,NativeSoftBodyReplayOffers.initial n r,0⟩

structure Ledger (home : Fin n→Nat) (s : State n b r) : Prop where
  early : Earlier home s.index.calendar
  mass : s.delivered+stock s.index.calendar=s.index.calendar.placed
  charged : s.index.calendar.placed≤s.index.visits
  bucketReads : s.index.calendar.inspected=s.index.calendar.cursor
  bound : s.index.calendar.cursor≤r

theorem blank (home : Fin n→Nat) (s : Carry n b) : Ledger home (initial r s) := by
  refine ⟨NativeSoftBodyReplayCalendar.initial home,?_,le_rfl,rfl,Nat.zero_le _⟩
  simp [initial,NativeSoftBodyReplayOffers.initial,NativeSoftBodyReplayCalendar.blank,stock,Vector.get]

def wake (owner : Fin n→Option (Fin b)) (cur : Fin r) (s : State n b r) : State n b r :=
  let w := NativeSoftBodyReplayCalendar.advance owner ⟨s.retained.raw,s.index.calendar⟩ cur
  ⟨{s.retained with raw:=w.raw},{s.index with calendar:=w.calendar},s.delivered+(w.raw.arrivals-s.retained.raw.arrivals)⟩

theorem woke {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b))
    (home : Fin n→Nat) (degree : T→Nat) (cur : Fin r) (book : Book A T) (s : State n b r)
    (ok : Valid addr owner home degree book s.retained.raw) (ledger : Ledger home s) :
    let z := wake owner cur s
    Valid addr owner home degree book z.retained.raw ∧ Ledger home z := by
  let start : NativeSoftBodyReplayCalendar.State n b r := ⟨s.retained.raw,s.index.calendar⟩
  let w := NativeSoftBodyReplayCalendar.advance owner start cur
  have paid : NativeSoftBodyReplayCalendar.TickFacts addr owner home degree book start w :=
    NativeSoftBodyReplayCalendar.walked addr owner home degree book _ start ok ledger.early
  have mass : w.raw.arrivals+stock w.calendar=s.retained.raw.arrivals+stock s.index.calendar := paid.mass
  have growth : s.retained.raw.arrivals≤w.raw.arrivals := paid.arrivals
  have reads : w.calendar.inspected+s.index.calendar.cursor=s.index.calendar.inspected+w.calendar.cursor := paid.reads
  have slots : w.calendar.placed=s.index.calendar.placed := paid.inserted
  have old := ledger.mass
  have probes := ledger.bucketReads
  refine ⟨paid.valid,paid.earlier,?_,?_,?_,?_⟩
  · change (s.delivered+(w.raw.arrivals-s.retained.raw.arrivals))+stock w.calendar=w.calendar.placed
    omega
  · change w.calendar.placed≤s.index.visits
    rw [slots];exact ledger.charged
  · change w.calendar.inspected=w.calendar.cursor
    omega
  · exact NativeSoftBodyReplayCalendar.bounded owner _ start ledger.bound

def close (home : Fin n→Nat) (cur : Fin r) (adjust : Fin n→ℝ≥0→ℝ) (s : State n b r)
    (out : NativeSoftBodyGrowingAccounts.State n b) : State n b r :=
  let index := match out.history with
    | [] => s.index
    | fresh::_ => NativeSoftBodyReplayOffers.arm home cur out.raw adjust s.index fresh
  ⟨out,index,s.delivered⟩

theorem closed (home : Fin n→Nat) (cur : Fin r) (adjust : Fin n→ℝ≥0→ℝ) (s : State n b r)
    (ledger : Ledger home s) (out : NativeSoftBodyGrowingAccounts.State n b) :
    Ledger home (close home cur adjust s out) := by
  cases rows : out.history with
  | nil => simpa only [close,rows] using ledger
  | cons new_ old =>
    let next := NativeSoftBodyReplayOffers.arm home cur out.raw adjust s.index new_
    have paid : NativeSoftBodyReplayOffers.Paid home s.index next :=
      NativeSoftBodyReplayOffers.armed home cur out.raw adjust s.index ledger.early new_
    have oldMass := ledger.mass
    have oldBound := ledger.charged
    have earned := paid.stock_
    have count := paid.within
    simp only [close,rows]
    refine ⟨paid.early,?_,?_,?_,?_⟩
    · change s.delivered+stock next.calendar=next.calendar.placed
      omega
    · change next.calendar.placed≤next.visits
      omega
    · exact paid.probes.trans (ledger.bucketReads.trans paid.cursor.symm)
    · change next.calendar.cursor≤r
      rw [paid.cursor];exact ledger.bound

end UndirectedSSSP.NativeSoftBodyReplayRuntime
