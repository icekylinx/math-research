import NativePatchedForest

/-! Count exactly the serial tests and direct-index updates of the
patched forest. The prefix scan is identical to the operational
take-while and stops at the first offer before the root's opening. -/

noncomputable section

namespace UndirectedSSSP.NativePatchedForestCost

open scoped NNReal
open ProxyCalendar (Offer)
open ClosedPhysicalRoot (Book)
open IndexedPassiveRetirement (Addressing Storage)
open NativeArchiveIndex (Tables)
open PhysicalBusiness (GraphRows)
open IndexedRootForest (Valid RegisteredRows RoutedArchive)
open NativePatchedForest (Clocked Segment Job Result fresh)

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {n a b r d : Nat} {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

structure Prefix where
  offers : List Offer
  serialChecks : Nat
  writes : Nat

/-- The extra counters record one comparison per examined head and one
index update per accepted head. The previously archived tail is untouched. -/
def scan (since : Nat) : List Offer → Prefix
  | [] => ⟨[],0,0⟩
  | o::old =>
    if since≤o.sentAt then
      let tail := scan since old
      ⟨o::tail.offers,tail.serialChecks+1,tail.writes+1⟩
    else ⟨[],1,0⟩

theorem scan_exact (since : Nat) (offers : List Offer) :
    let count := scan since offers
    count.offers = fresh since offers ∧ count.writes = count.offers.length ∧ count.serialChecks≤count.writes+1 := by
  induction offers with
  | nil => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | cons o old ih =>
    by_cases isNew : since≤o.sentAt
    · simp only [scan,isNew,ite_true,fresh,List.takeWhile_cons,decide_true,List.length_cons]
      exact ⟨congrArg (List.cons o) ih.1,congrArg (· + 1) ih.2.1,Nat.succ_le_succ ih.2.2⟩
    · simp [scan,isNew,fresh]

structure Update (addressRoot : Vector Nat d) (entry after : Book A T) (r : Nat) where
  index : Tables r d
  correct : Valid addressRoot after index
  clocked : Clocked after
  serialChecks : Nat
  writes : Nat
  checks_le : serialChecks≤writes+1
  archive_growth : after.offers.length = writes + entry.offers.length

/-- Feed the measured prefix to exactly the same direct-address
operation as the uninstrumented forest. -/
def update (compare : DecidableLE ℝ) (addressRoot : Vector Nat d) (entry after : Book A T)
    (index : Tables r d) (valid : Valid addressRoot entry index) (clocked : Clocked entry)
    (segment : Segment addressRoot entry after) : Update addressRoot entry after r := by
  let read := scan entry.next after.offers
  obtain ⟨same,writes,checks⟩ := scan_exact entry.next after.offers
  obtain ⟨offered,routed,nowClocked⟩ := segment.fresh_exact clocked
  change read.offers = fresh entry.next after.offers at same
  rw [← same] at offered routed
  refine ⟨NativeArchiveIndex.feedWritten compare addressRoot index read.offers,⟨?_,?_⟩,nowClocked,
    read.serialChecks,read.writes,checks,?_⟩
  · rw [offered]
    exact NativeArchiveIndex.feedWritten_agrees compare valid.1 read.offers
  · intro o found
    rw [offered] at found
    exact (List.mem_append.mp found).elim (routed o) (valid.2 o)
  · rw [offered,List.length_append]
    exact congrArg (· + entry.offers.length) writes.symm

omit [DecidableEq A] [DecidableEq T] in
theorem update_index (compare : DecidableLE ℝ) (addressRoot : Vector Nat d) (entry after : Book A T)
    (index : Tables r d) (valid : Valid addressRoot entry index) (clocked : Clocked entry)
    (segment : Segment addressRoot entry after) :
    (update compare addressRoot entry after index valid clocked segment).index =
      (NativePatchedForest.advanceIndex compare addressRoot entry after index valid clocked segment).val := by
  change NativeArchiveIndex.feedWritten compare addressRoot index (scan entry.next after.offers).offers =
    NativeArchiveIndex.feedWritten compare addressRoot index (fresh entry.next after.offers)
  rw [(scan_exact entry.next after.offers).1]

structure Measured (A : Type*) (addr : Addressing T n) (addressRoot : Vector Nat d) (r : Nat) where
  result : Result A T r addressRoot addr
  activationChecks : Nat
  serialChecks : Nat
  writes : Nat

/-- Count activation tests, inspected serials, and index updates while
running the same typed jobs and retaining the same physical store. -/
def runJobs {addr : Addressing T n} (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (sourceFlags : Vector Bool r) :
    (jobs : List (Job addr rows A r a b)) → (book : Book A T) → (index : Tables r d) →
      (store : Storage n ℝ≥0) → Valid addressRoot book index →
      store.view addr=book.physical.bank → Clocked book → Measured A addr addressRoot r
  | [],book,index,store,valid,bank,clocked =>
    ⟨⟨⟨book,[]⟩,index,store,valid,bank,clocked⟩,0,0,0⟩
  | job::later,book,index,store,valid,bank,clocked =>
    if NativeArchiveIndex.enabled sourceFlags index job.indexed.root then
      let current := NativePatchedForest.runJob compare addressRoot job book store index valid
      let exactJob := NativePatchedForest.runJob_exact compare addressRoot job book store index valid bank
      let segment : Segment addressRoot book current.1.after := by
        rw [exactJob.1]
        exact NativePatchedForest.job_segment addressRoot rows registered job.original book
      let next := update compare addressRoot book current.1.after index valid clocked segment
      let rest := runJobs compare addressRoot rows registered sourceFlags later current.1.after next.index current.2
        next.correct exactJob.2 next.clocked
      let result := rest.result
      ⟨⟨⟨result.output.book,current.1::result.output.opened⟩,result.index,result.store,result.correctIndex,
        result.correctBank,result.clocked⟩,rest.activationChecks+1,next.serialChecks+rest.serialChecks,
        next.writes+rest.writes⟩
    else
      let rest := runJobs compare addressRoot rows registered sourceFlags later book index store valid bank clocked
      ⟨rest.result,rest.activationChecks+1,rest.serialChecks,rest.writes⟩

theorem runJobs_counts {addr : Addressing T n} (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (sourceFlags : Vector Bool r)
    (jobs : List (Job addr rows A r a b)) (book : Book A T) (index : Tables r d) (store : Storage n ℝ≥0)
    (valid : Valid addressRoot book index) (bank : store.view addr=book.physical.bank) (clocked : Clocked book) :
    let measured := runJobs compare addressRoot rows registered sourceFlags jobs book index store valid bank clocked
    measured.activationChecks=jobs.length ∧ measured.serialChecks≤measured.writes+measured.result.output.opened.length ∧
      measured.result.output.book.offers.length=measured.writes+book.offers.length := by
  induction jobs generalizing book index store with
  | nil => simp [runJobs]
  | cons job later ih =>
    by_cases active : NativeArchiveIndex.enabled sourceFlags index job.indexed.root=true
    · let current := NativePatchedForest.runJob compare addressRoot job book store index valid
      have exactJob := NativePatchedForest.runJob_exact compare addressRoot job book store index valid bank
      have segment : Segment addressRoot book current.1.after := by
        rw [exactJob.1]
        exact NativePatchedForest.job_segment addressRoot rows registered job.original book
      let next := update compare addressRoot book current.1.after index valid clocked segment
      let rest := runJobs compare addressRoot rows registered sourceFlags later current.1.after next.index current.2
        next.correct exactJob.2 next.clocked
      obtain ⟨activation,serial,growth⟩ := ih current.1.after next.index current.2 next.correct exactJob.2 next.clocked
      simp only [runJobs,active,ite_true,List.length_cons]
      change rest.activationChecks+1=later.length+1 ∧
        next.serialChecks+rest.serialChecks≤next.writes+rest.writes+(rest.result.output.opened.length+1) ∧
        rest.result.output.book.offers.length=next.writes+rest.writes+book.offers.length
      have checks := next.checks_le
      have appended := next.archive_growth
      change rest.serialChecks≤rest.writes+rest.result.output.opened.length at serial
      change rest.result.output.book.offers.length=rest.writes+current.1.after.offers.length at growth
      exact ⟨congrArg (· + 1) activation,by omega,by omega⟩
    · obtain ⟨activation,serial,growth⟩ := ih book index store valid bank clocked
      simpa only [runJobs,active,ite_false,List.length_cons] using
        ⟨congrArg (· + 1) activation,serial,growth⟩

theorem runJobs_exact {addr : Addressing T n} (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (book : Book A T) (index : Tables r d) (store : Storage n ℝ≥0)
    (valid : Valid addressRoot book index) (bank : store.view addr=book.physical.bank) (clocked : Clocked book) :
    (runJobs compare addressRoot rows registered (NativeArchiveIndex.seeds r seeds) jobs book index store
      valid bank clocked).result.output = NativeRootForest.run rows seeds (jobs.map Job.original) book := by
  induction jobs generalizing book index store with
  | nil => rfl
  | cons job later ih =>
    have guard := (NativeArchiveIndex.enabled_exact seeds book valid.1 job.indexed.root).trans
      (congrArg (GraphForest.rootEnabled seeds book) job.indexed.named)
    by_cases active : NativeArchiveIndex.enabled (NativeArchiveIndex.seeds r seeds) index job.indexed.root=true
    · have openRoot : GraphForest.rootEnabled seeds book job.original.id=true := guard.symm.trans active
      let current := NativePatchedForest.runJob compare addressRoot job book store index valid
      have exactJob := NativePatchedForest.runJob_exact compare addressRoot job book store index valid bank
      have segment : Segment addressRoot book current.1.after := by
        rw [exactJob.1]
        exact NativePatchedForest.job_segment addressRoot rows registered job.original book
      let next := update compare addressRoot book current.1.after index valid clocked segment
      have rest := ih current.1.after next.index current.2 next.correct exactJob.2 next.clocked
      simp only [runJobs,active,ite_true,List.map_cons,NativeRootForest.run,openRoot]
      rw [rest,exactJob.1]
    · have cold : ¬GraphForest.rootEnabled seeds book job.original.id=true := fun e => active (guard.trans e)
      simpa [runJobs,NativeRootForest.run,active,cold] using ih book index store valid bank clocked

def run (addr : Addressing T n) (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (book : Book A T)
    (routed : RoutedArchive addressRoot book.offers) (clocked : Clocked book) :
    Measured A addr addressRoot r :=
  runJobs compare addressRoot rows registered (NativeArchiveIndex.seeds r seeds) jobs book
    (NativeArchiveIndex.build compare r addressRoot book.offers) (Storage.load addr book.physical.bank)
    ⟨NativeArchiveIndex.build_agrees compare r addressRoot book.offers,routed⟩ (Storage.load_view ..) clocked

theorem run_exact (addr : Addressing T n) (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (book : Book A T)
    (routed : RoutedArchive addressRoot book.offers) (clocked : Clocked book) :
    (run addr compare addressRoot rows registered seeds jobs book routed clocked).result.output =
      (NativePatchedForest.run addr compare addressRoot rows registered seeds jobs book routed clocked).output :=
  (runJobs_exact compare addressRoot rows registered seeds jobs book _ _ _ _ clocked).trans
    (NativePatchedForest.run_exact addr compare addressRoot rows registered seeds jobs book routed clocked).symm

/-- Beyond initial table construction, each newly appended proposal costs
one update and at most one serial test, plus one test per opened root. -/
theorem archive_work (addr : Addressing T n) (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (book : Book A T)
    (routed : RoutedArchive addressRoot book.offers) (clocked : Clocked book) :
    let measured := run addr compare addressRoot rows registered seeds jobs book routed clocked
    measured.activationChecks + measured.serialChecks + measured.writes ≤
      jobs.length + measured.result.output.opened.length +
        2 * (measured.result.output.book.offers.length - book.offers.length) := by
  intro measured
  obtain ⟨activation,serial,growth⟩ := runJobs_counts compare addressRoot rows registered (NativeArchiveIndex.seeds r seeds)
    jobs book (NativeArchiveIndex.build compare r addressRoot book.offers) (Storage.load addr book.physical.bank)
    ⟨NativeArchiveIndex.build_agrees compare r addressRoot book.offers,routed⟩ (Storage.load_view ..) clocked
  change measured.activationChecks=jobs.length at activation
  change measured.serialChecks≤measured.writes+measured.result.output.opened.length at serial
  change measured.result.output.book.offers.length=measured.writes+book.offers.length at growth
  omega

end UndirectedSSSP.NativePatchedForestCost
