import NativeSoftBodyHomeExposure
import NativeSoftBodyHomeRoot
import NativeSoftBodyHomeMeter
import NativeSoftBodyChildFinish
import NativeSoftBodyGrowingAccounts
import NativeSoftBodyReplayRuntime
import NativeSoftBodyReplayCoverage

/-! Root handoff for the combined original-home cursor and price residual
calendar. Session close and header retention preserve the same physical
raw and pending words. Guard and journal scans are counted separately from
the direct root-slot reads. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeArchive
open scoped NNReal
open NativeSoftBodyGrowingDirectory (Plan)
open NativeSoftBodyGrowingBodies (width)
open NativeSoftBodyGrowingPool (Pool)
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyWarmProgram (Page)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeSoftBodyHomeCoverage (Past)
open IndexedPassiveRetirement (Addressing)
open ClosedPhysicalRoot (Book)
variable {g : MarkTree.Tree ℝ} (plans : Vector (Plan n g) b) (owners : Array Nat) (page : Page room)

theorem expire_shared (d : NativeSoftBodyFusedRoster.Directory n m) (r : Resident n m b) :
    (NativeSoftBodyGrowingBoot.expire owners page d r).state.bank.shared=r.state.bank.shared := by
  let cold := {r.cursor with previous:=0}
  let steps := WarmDepths.crossed 0 r.cursor.previous
  let cooled := steps.foldl (NativeSoftBodyGrowingCrossings.cross owners page d cold false) r.state
  exact (NativeSoftBodyGrowingSupply.closed owners page cold d cooled (List.finRange m)).trans
    (NativeSoftBodyHomeCrossings.walked owners page d cold false r.state steps)

theorem stopped (pool : Pool n (width plans)) :
    (NativeSoftBodyGrowingAccounts.stop plans owners page pool).current=pool.current := by
  have each (s : Pool n (width plans)) (j : Fin b) :
      (NativeSoftBodyGrowingAccounts.stopBody plans owners page s j).current=s.current :=
    congrArg (·.carry) (expire_shared owners page (plans.get j).directory (NativeSoftBodyGrowingPool.active s j))
  have all (xs : List (Fin b)) (s : Pool n (width plans)) :
      (xs.foldl (NativeSoftBodyGrowingAccounts.stopBody plans owners page) s).current=s.current := by
    induction xs generalizing s with
    | nil => rfl
    | cons j xs ih => exact (ih _).trans (each s j)
  exact all _ pool

structure State (n b r : Nat) where
  replay : NativeSoftBodyReplayRuntime.State n b r
  cursor : NativeSoftBodyHomeCalendar.Cursor n
  last : Nat
  rowReads : Nat
  journalReads : Nat
  templateCells : Nat
  rosterRows : Nat
  launched : Nat
  measured : NativeSoftBodyHomeMeter.Meter
  failed : Nat
  failedByRoot : List (Nat × Nat)

def fromRows (tab : Vector (List (NativeSoftBodyHomeCalendar.Event n)) r) (raw : Carry n b) : State n b r :=
  ⟨NativeSoftBodyReplayRuntime.initial r raw,⟨(List.finRange r).map tab.get,0,0⟩,0,0,0,0,0,0,NativeSoftBodyHomeMeter.zero,0,[]⟩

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
  cells : s.templateCells=s.launched*(b*n)
  probes : (s.failedByRoot.map Prod.snd).sum=s.failed
  launched : s.failedByRoot.length=s.launched
  noRowScan : s.rowReads=0
  charge : s.cursor.delivered+NativeSoftBodyHomeCalendar.mass s.cursor.rest≤2*roster.length

theorem start (r : Nat) (book : Book A T) (c : Carry n b) (good : Valid addr owner home degree book c) (quiet : NativeSoftBodyParkedGuard.Parked c) :
    Ready addr owner home degree roster book (initial addr home r roster c) := by
  refine ⟨good,NativeSoftBodyReplayRuntime.blank home c,?_,rfl,by decide,?_,quiet,by simp [initial,fromRows],rfl,rfl,rfl,?_⟩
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

def save (cur : Fin r) (adjust : Fin n→ℝ≥0→ℝ) (s : State n b r)
    (out : NativeSoftBodyHomePool.State n (width plans)) (nrows misses : Nat) : State n b r :=
  let finish := NativeSoftBodyChildFinish.stop owner owners page plans out.pool
  let archive : NativeSoftBodyGrowingAccounts.State n b := ⟨NativeSoftBodyFrontierTransaction.retain finish.current page,
    NativeSoftBodyGrowingAccounts.collect finish::s.replay.retained.history⟩
  let next := NativeSoftBodyReplayRuntime.close home cur adjust s.replay archive
  {s with replay:=next,rowReads:=s.rowReads+out.rowReads,journalReads:=s.journalReads+out.journalReads,
    templateCells:=s.templateCells+b*n,rosterRows:=s.rosterRows+nrows,
    launched:=s.launched+1,measured:=NativeSoftBodyHomeMeter.observe s.measured finish,
    failed:=s.failed+misses,failedByRoot:=(cur.val,misses)::s.failedByRoot}

theorem saved (cur : Fin r) (adjust : Fin n→ℝ≥0→ℝ) (s : State n b r) (atDate : s.last=cur.val)
    (out : NativeSoftBodyHomePool.State n (width plans)) (nrows misses : Nat) (before after_ : Book A T)
    (ready : Ready addr owner home degree roster before s)
    (good : NativeSoftBodyHomePool.Good addr owner home degree roster cur.val after_ out)
    (well : NativeSoftBodyWarmProgram.Good page) (history : NativeSoftBodyWarmProgram.Logged page) :
    Ready addr owner home degree roster after_ (save plans owners page owner home cur adjust s out nrows misses) := by
  let stop := NativeSoftBodyChildFinish.stop owner owners page plans out.pool
  let archive : NativeSoftBodyGrowingAccounts.State n b := ⟨NativeSoftBodyFrontierTransaction.retain stop.current page,
    NativeSoftBodyGrowingAccounts.collect stop::s.replay.retained.history⟩
  let extra := NativeSoftBodyHomeNative.lifetime addr owner home degree after_ roster cur.val
  have complete := NativeSoftBodyChildFinish.stopped owner owners page addr home degree after_ extra plans out.pool good.banks
    ⟨good.banks.observed,good.past,good.parked⟩
  have accounted := NativeSoftBodyFrontierTransaction.retained addr owner home degree stop.current complete.1.observed page well history
  have priced := NativeSoftBodyReplayRuntime.closed home cur adjust s.replay ready.replay archive
  refine ⟨accounted,priced,?_,ready.rows,ready.next,ready.shape,?_,?_,?_,?_,?_,ready.charge⟩
  · intro t listed j owns earlier alive z raw
    have limit := ready.next
    rw [atDate] at limit
    exact complete.2.2.1 t listed j owns (earlier.trans_le limit) alive z raw
  · exact complete.2.2.2
  · change s.templateCells+b*n=(s.launched+1)*(b*n)
    rw [ready.cells,Nat.add_mul,Nat.one_mul]
  · change misses+(s.failedByRoot.map Prod.snd).sum=s.failed+misses
    rw [ready.probes,Nat.add_comm]
  · exact congrArg (·+1) ready.launched
  · change s.rowReads+out.rowReads=0
    rw [ready.noRowScan,good.noRowScan]

end UndirectedSSSP.NativeSoftBodyHomeArchive
