import NativeSoftBodyLocalRoot
import NativeSoftBodyLocalFinish
import NativeSoftBodyHomeExposure
import NativeSoftBodyReplayRuntime

/-! Hand off compact native donor roots on their shared global book. The
persistent reverse-number page is allocated once. Each opening appends its
actual scatter writes, measured recursive failures, and emitted mailbox
traffic to the root ledger. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalArchive
open scoped NNReal
open NativeSoftBodyLocalTemplates (Body)
open NativeSoftBodyLocalPool (dimensions Pool)
open NativeSoftBodyWarmProgram (Page)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyHomeCoverage (Past)
open NativeSoftBodyLocalNumbers (Index)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)
variable {g : MarkTree.Tree ℝ} (plans : Vector (Body n g) b) (owners : Array Nat) (page : Page room)

structure Sample where
  root : Nat
  failed : Nat
  cells : Nat

structure State (n b r : Nat) where
  replay : NativeSoftBodyReplayRuntime.State n b r
  cursor : NativeSoftBodyHomeCalendar.Cursor n
  last : Nat
  journalReads : Nat
  rosterRows : Nat
  launched : Nat
  measured : NativeSoftBodyHomeMeter.Meter
  failed : Nat
  samples : List Sample
  numbers : Index n
  mailboxWrites : Nat
  rowReads : Nat

def State.failedByRoot (s : State n b r) := s.samples.map (fun c => (c.root,c.failed))

def State.templateCells (s : State n b r) := s.numbers.writes

def fromRows (tab : Vector (List (NativeSoftBodyHomeCalendar.Event n)) r) (raw : Carry n b) : State n b r :=
  ⟨NativeSoftBodyReplayRuntime.initial r raw,⟨(List.finRange r).map tab.get,0,0⟩,0,0,0,0,NativeSoftBodyHomeMeter.zero,
    0,[],NativeSoftBodyLocalNumbers.initial n,0,0⟩

def initial (addr : Addressing T n) (home : Fin n→Nat) (r : Nat) (roster : List T) (raw : Carry n b) : State n b r :=
  fromRows (NativeSoftBodyHomeDirectory.table addr home r roster) raw

variable {A T : Type} [DecidableEq T] (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat)
variable (degree : T→Nat) (roster : List T)
structure Ready (book : Book A T) (s : State n b r) : Prop where
  raw : Valid addr owner home degree book s.replay.retained.raw
  replay : NativeSoftBodyReplayRuntime.Ledger home s.replay
  past : Past addr owner home roster s.cursor.reads s.replay.retained.raw
  rows : s.cursor.rest=(NativeSoftBodyHomeCalendar.arrange addr home r roster).drop s.cursor.reads
  next : s.cursor.reads≤s.last+1
  shape : s.cursor.reads+s.cursor.rest.length=r
  parked : NativeSoftBodyParkedGuard.Parked s.replay.retained.raw
  cells : (s.samples.map Sample.cells).sum=s.numbers.writes
  probes : (s.samples.map Sample.failed).sum=s.failed
  launched : s.samples.length=s.launched
  noRowScan : s.rowReads=0
  charge : s.cursor.delivered+NativeSoftBodyHomeCalendar.mass s.cursor.rest≤2*roster.length

theorem start (r : Nat) (book : Book A T) (c : Carry n b) (good : Valid addr owner home degree book c) (quiet : NativeSoftBodyParkedGuard.Parked c) :
    Ready addr owner home degree roster book (initial addr home r roster c) := by
  refine ⟨good,NativeSoftBodyReplayRuntime.blank home c,?_,rfl,by decide,?_,quiet,rfl,rfl,rfl,rfl,?_⟩
  · intro t ht j owns less
    change home (addr.slot t)<0 at less
    omega
  · simp [initial,fromRows]
  · simpa only [initial,fromRows,NativeSoftBodyHomeDirectory.table,NativeSoftBodyHomeCalendar.arrange,Nat.zero_add] using NativeSoftBodyHomeCalendar.bound addr home r roster

private theorem prices (fuel : Nat) (s : NativeSoftBodyReplayCalendar.State n b r) (book : Book A T)
    (ok : Valid addr owner home degree book s.raw) (early : NativeSoftBodyReplayCalendar.Earlier home s.calendar)
    (old : Past addr owner home roster root s.raw) :
    Past addr owner home roster root (NativeSoftBodyReplayCalendar.walk owner fuel s).raw := by
  induction fuel generalizing s with
  | zero => exact old
  | succ k ih =>
    have next := NativeSoftBodyReplayCalendar.ticked addr owner home degree book s ok early
    apply ih (NativeSoftBodyReplayCalendar.tick owner s) next.valid next.earlier
    by_cases hit : s.calendar.cursor<r
    · let i : Fin (r+1) := ⟨s.calendar.cursor,by omega⟩
      let xs := s.calendar.slabs.get i
      have ready := NativeSoftBodyReplayCalendar.posted addr owner home degree book s.raw ok xs
      have same (zs : List (NativeSoftBodyReplayCalendar.Receipt n)) (a : Carry n b) :
          (NativeSoftBodyReplayCalendar.post owner zs a).storage=a.storage := by
        induction zs generalizing a with
        | nil => rfl
        | cons z zs more => exact more (NativeSoftBodyGrowingDelivery.note owner a z.1)
      simp only [NativeSoftBodyReplayCalendar.tick,hit,↓reduceDIte]
      intro t seen j which before_ alive z value
      rw [same] at alive value
      exact (ready.2.2 _ j).mpr (.inl (old t seen j which before_ alive z value))
    · simpa only [NativeSoftBodyReplayCalendar.tick,hit,↓reduceDIte] using old

def wake (cur : Fin r) (s : State n b r) : State n b r :=
  let replay := NativeSoftBodyReplayRuntime.wake owner cur s.replay
  let found := NativeSoftBodyHomeCalendar.openAt owner (cur.val+1-s.cursor.reads) s.cursor replay.retained.raw
  {s with replay:={replay with retained:={replay.retained with raw:=found.2}},cursor:=found.1,last:=cur.val}

theorem wokeAt (cur : Fin r) (s : State n b r) (book : Book A T) (good : Ready addr owner home degree roster book s)
    (forward : s.last≤cur.val) :
    Ready addr owner home degree roster book (wake owner cur s) ∧ (wake owner cur s).cursor.reads=cur.val+1 := by
  let replay := NativeSoftBodyReplayRuntime.wake owner cur s.replay
  have init := NativeSoftBodyReplayRuntime.woke addr owner home degree cur book s.replay good.raw good.replay
  have prior : Past addr owner home roster s.cursor.reads replay.retained.raw :=
    prices addr owner home degree roster _ ⟨s.replay.retained.raw,s.replay.index.calendar⟩ book good.raw good.replay.early good.past
  let fuel := cur.val+1-s.cursor.reads
  let next := NativeSoftBodyHomeCalendar.openAt owner fuel s.cursor replay.retained.raw
  have advanced := NativeSoftBodyHomeCalendar.opened addr owner home degree book fuel s.cursor replay.retained.raw init.1
  have past := NativeSoftBodyHomeExposure.advance addr owner home degree book roster cur s.cursor replay.retained.raw init.1 good.rows prior
  have length_ := congrArg List.length advanced.2.2.2
  simp only [List.length_drop] at length_
  have room := cur.isLt
  have atMost := good.next
  have total := good.shape
  have spent : next.1.reads+next.1.rest.length=s.cursor.reads+s.cursor.rest.length := advanced.2.2.1
  have length' : next.1.rest.length=s.cursor.rest.length-fuel := length_
  have rr : next.1.reads=cur.val+1 := by dsimp only [fuel] at length';omega
  refine ⟨?_,rr⟩
  have supplied : Past addr owner home roster next.1.reads next.2 := by rw [rr];exact past
  refine ⟨advanced.1,⟨init.2.early,init.2.mass,init.2.charged,init.2.bucketReads,init.2.bound⟩,supplied,?_,rr.le,spent.trans total,?_,good.cells,good.probes,good.launched,good.noRowScan,advanced.2.1.le.trans good.charge⟩
  · change next.1.rest=(NativeSoftBodyHomeCalendar.arrange addr home r roster).drop next.1.reads
    rw [show next.1.rest=s.cursor.rest.drop fuel from advanced.2.2.2,good.rows,List.drop_drop,rr]
    congr 1
    dsimp only [fuel];omega
  · have pre : NativeSoftBodyParkedGuard.Parked replay.retained.raw := NativeSoftBodyParkedGuard.dynamic owner _
        ⟨s.replay.retained.raw,s.replay.index.calendar⟩ good.parked
    exact NativeSoftBodyParkedGuard.static_ owner fuel s.cursor replay.retained.raw pre

theorem woke (cur : Fin r) (s : State n b r) (book : Book A T) (good : Ready addr owner home degree roster book s)
    (forward : s.last≤cur.val) : Ready addr owner home degree roster book (wake owner cur s) :=
  (wokeAt addr owner home degree roster cur s book good forward).1

def save (cur : Fin r) (adjust : Fin n→ℝ≥0→ℝ) (s : State n b r) (index : Index n)
    (pool : Pool n (dimensions plans)) (nrows misses : Nat) : State n b r :=
  let final := NativeSoftBodyLocalFinish.run owner owners page plans pool s.measured
  let archive : NativeSoftBodyGrowingAccounts.State n b :=
    ⟨NativeSoftBodyFrontierTransaction.retain final.current page,final.prices::s.replay.retained.history⟩
  let next := NativeSoftBodyReplayRuntime.close home cur adjust s.replay archive
  {s with
    replay := next
    journalReads := s.journalReads+pool.journalReads
    rosterRows := s.rosterRows+nrows
    launched := s.launched+1
    measured := final.meter
    failed := s.failed+misses
    samples := ⟨cur.val,misses,final.ticketCells⟩::s.samples
    numbers := index
    mailboxWrites := s.mailboxWrites+final.reports
    rowReads := s.rowReads+pool.rowReads}

theorem saved (cur : Fin r) (adjust : Fin n→ℝ≥0→ℝ) (s : State n b r)
    (atDate : s.last=cur.val) (index : Index n) (writes : index.writes=s.numbers.writes+NativeSoftBodyLocalFinish.cells plans)
    (pool : Pool n (dimensions plans)) (nrows misses : Nat) (before after_ : Book A T)
    (ready : Ready addr owner home degree roster before s)
    (good : NativeSoftBodyLocalPool.Good addr owner home degree roster cur.val after_ pool.current)
    (well : NativeSoftBodyWarmProgram.Good page) (history : NativeSoftBodyWarmProgram.Logged page) :
    Ready addr owner home degree roster after_ (save plans owners page owner home cur adjust s index pool nrows misses) := by
  let final := NativeSoftBodyLocalFinish.run owner owners page plans pool s.measured
  let archive : NativeSoftBodyGrowingAccounts.State n b :=
    ⟨NativeSoftBodyFrontierTransaction.retain final.current page,final.prices::s.replay.retained.history⟩
  have closed := NativeSoftBodyLocalFinish.good owner owners page plans pool addr home degree roster cur.val after_ s.measured good
  have retained := NativeSoftBodyFrontierTransaction.retained addr owner home degree final.current closed.valid page well history
  have paid := NativeSoftBodyReplayRuntime.closed home cur adjust s.replay ready.replay archive
  refine ⟨retained,paid,?_,ready.rows,ready.next,ready.shape,closed.parked,?_,?_,?_,?_,ready.charge⟩
  · intro t present j owns earlier alive z written
    have limit := ready.next
    rw [atDate] at limit
    exact closed.current t present j owns (earlier.trans_le limit) alive z written
  · change final.ticketCells+(s.samples.map Sample.cells).sum=index.writes
    rw [show final.ticketCells=NativeSoftBodyLocalFinish.cells plans from NativeSoftBodyLocalFinish.counted owner owners page plans pool s.measured,ready.cells,writes,Nat.add_comm]
  · change misses+(s.samples.map Sample.failed).sum=s.failed+misses
    rw [ready.probes,Nat.add_comm]
  · exact congrArg (·+1) ready.launched
  · change s.rowReads+pool.rowReads=0
    rw [ready.noRowScan,pool.noRowScan]

end UndirectedSSSP.NativeSoftBodyLocalArchive
