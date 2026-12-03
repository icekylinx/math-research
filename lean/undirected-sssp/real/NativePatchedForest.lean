import NativePatchedRun
import IndexedRootForest
import NativeRootReceipts

/-! Thread a shared physical raw bank and the scalar archive index
through the heterogeneous native roots. A root's fresh offers are its
chronological prefix, so no later root scans the prior archive. -/

noncomputable section

namespace UndirectedSSSP.NativePatchedForest

open scoped NNReal
open NativeCuts (Clock Cut)
open PhysicalBusiness (GraphRows)
open ClosedPhysicalRoot (Book Ports)
open IndexedPassiveRetirement (Addressing Storage)
open NativeArchiveIndex (Tables)
open NativeRootForest (Executed)
open IndexedRootForest (Routes RegisteredRows RoutedArchive)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {n a b r d : Nat} {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

def Clocked (book : Book A T) : Prop :=
  ∀ o∈book.offers, o.sentAt<book.next

structure Segment (addressRoot : Vector Nat d) (entry after : Book A T) : Prop where
  monotone : entry.next≤after.next
  appended : ∃ added, after.offers = added++entry.offers ∧
    ∀ o∈added, entry.next≤o.sentAt ∧ o.sentAt<after.next ∧ Routes addressRoot o.destination o.targetRoot

omit [DecidableEq A] [DecidableEq T] in
theorem Segment.start (addressRoot : Vector Nat d) (book : Book A T) : Segment addressRoot book book :=
  ⟨le_rfl,[],rfl,fun _ h => by contradiction⟩

omit [DecidableEq A] in
private theorem Segment.callback (addressRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addressRoot rows) (entry before : Book A T)
    (prior : Segment addressRoot entry before) (ports : Ports A T) (cuts : A → Cut ℝ)
    (handle : A) (key : ℝ) :
    Segment addressRoot entry (ClosedPhysicalRoot.work ports rows cuts handle key before).1 := by
  let fire := ClosedPhysicalRoot.event ports handle key before.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate ports cuts) fire before.physical
  let front := fun y => cuts (ports.destination y)
  let proposals := (rows.deliver fire front snapshot).2
  let writes := proposals.map (ScalarExecution.Proposal.written fire)
  obtain ⟨old,offered,good⟩ := prior.appended
  refine ⟨prior.monotone.trans (Nat.le_succ _),writes++old,?_,?_⟩
  · change writes++before.offers = (writes++old)++entry.offers
    rw [offered,List.append_assoc]
  · intro o found
    rcases List.mem_append.mp found with fresh | existing
    · obtain ⟨q,sent,rfl⟩ := List.mem_map.mp fresh
      exact ⟨prior.monotone,Nat.lt_succ_self _,NativePrices.delivery_targets rows fire snapshot front
        (fun target => Routes addressRoot target.address target.root) registered q sent⟩
    · obtain ⟨start,latest,routed⟩ := good o existing
      exact ⟨start,latest.trans (Nat.lt_succ_self _),routed⟩

theorem job_segment (addressRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addressRoot rows) (job : NativeRootForest.Job A T) (book : Book A T) :
    Segment addressRoot book (job.run rows book).after := by
  have kept := NativeRootReceipts.preserves rows (Segment addressRoot book) [job.id] [job]
    (fun j _ cuts h key before prior =>
      Segment.callback addressRoot rows registered book before prior j.location.ports cuts h key)
    book (Segment.start addressRoot book)
  have openRoot : GraphForest.rootEnabled [job.id] book job.id = true :=
    (GraphActivation.enabled_iff [job.id] book job.id).mpr (.inl (List.mem_cons_self ..))
  simpa only [NativeRootForest.run,openRoot,ite_true] using kept

/-- Reading the new interval of serials visits only this root's own
offers, then stops at the first offer preceding its entry serial. -/
def fresh (since : Nat) (offers : List ProxyCalendar.Offer) : List ProxyCalendar.Offer :=
  offers.takeWhile fun offer => decide (since≤offer.sentAt)

private theorem takeWhile_prefix {X : Type*} (keep : X → Bool) (first rest : List X)
    (selected : ∀ x∈first, keep x=true) (skip : ∀ x∈rest, keep x=false) :
    (first++rest).takeWhile keep = first := by
  induction first with
  | nil =>
    cases rest with
    | nil => rfl
    | cons h tail => simp [skip h (List.mem_cons_self ..)]
  | cons h tail ih =>
    simp [selected h (List.mem_cons_self ..),
      ih (fun x mem => selected x (List.mem_cons_of_mem _ mem))]

omit [DecidableEq A] [DecidableEq T] in
theorem Segment.fresh_exact {addressRoot : Vector Nat d} {entry after : Book A T}
    (segment : Segment addressRoot entry after) (clocked : Clocked entry) :
    let added := fresh entry.next after.offers
    after.offers = added++entry.offers ∧
      (∀ o∈added, Routes addressRoot o.destination o.targetRoot) ∧ Clocked after := by
  obtain ⟨new,all,written⟩ := segment.appended
  have actual : fresh entry.next after.offers=new := by
    rw [all]
    apply takeWhile_prefix
    · exact fun o mem => decide_eq_true (written o mem).1
    · exact fun o mem => decide_eq_false (Nat.not_le_of_lt (clocked o mem))
  change after.offers = fresh entry.next after.offers++entry.offers ∧
    (∀ o∈fresh entry.next after.offers,Routes addressRoot o.destination o.targetRoot) ∧ Clocked after
  rw [actual]
  refine ⟨all,fun o mem => (written o mem).2.2,?_⟩
  intro o present
  rw [all] at present
  rcases List.mem_append.mp present with later | previously
  · exact (written o later).2.1
  · exact (clocked o previously).trans_le segment.monotone

/-- Static job data share the finite physical store's address space. The
typed calendar continues to have its own shape, ports, and writer index. -/
structure Job (addr : Addressing T n) (rows : GraphRows g point) (A : Type*) (boot physical ready : Nat) where
  indexed : IndexedRootForest.Job A T boot
  setup : NativePatchedCallback.Setup indexed.original.location rows n
  same : setup.addr=addr
  dispatch : IndexedNativeCalendar.Dispatch indexed.original.location.ports rows physical ready

def Job.original {addr : Addressing T n} {rows : GraphRows g point} (job : Job addr rows A r a b) :
    NativeRootForest.Job A T := job.indexed.original

private def runQuoted {addr : Addressing T n} {rows : GraphRows g point} (compare : DecidableLE ℝ)
    (job : Job addr rows A r a b) (book : Book A T) (store : Storage n ℝ≥0) (price : A → ℝ)
    (bounds : (NativeSchedule.lowerCut (ArchiveRoot.extrema job.original.handles price).1).Included
      ⟨(ArchiveRoot.extrema job.original.handles price).2,true⟩) : Executed A T × Storage n ℝ≥0 :=
  let window := ArchiveRoot.extrema job.original.handles price
  let control := NativePhysicalCalendar.initial book price window.1
  let state := NativePatchedRun.execute job.setup job.dispatch compare (job.original.layout book)
    window.1 ⟨window.2,true⟩ bounds control store
  (⟨job.original,book,(state.1.control,state.2)⟩,state.1.dual.raw.store)

private theorem runQuoted_exact {addr : Addressing T n} {rows : GraphRows g point} (compare : DecidableLE ℝ)
    (job : Job addr rows A r a b) (book : Book A T) (store : Storage n ℝ≥0)
    (price : A → ℝ) (samePrice : price=job.original.quote book) (bank : store.view addr=book.physical.bank)
    (bounds : (NativeSchedule.lowerCut (ArchiveRoot.extrema job.original.handles price).1).Included
      ⟨(ArchiveRoot.extrema job.original.handles price).2,true⟩) :
    let result := runQuoted compare job book store price bounds
    result.1=job.original.run rows book ∧ result.2.view addr=result.1.after.physical.bank := by
  subst price
  have localBank : store.view job.setup.addr=book.physical.bank := by rw [job.same]; exact bank
  obtain ⟨exactRun,valid,_⟩ := NativePatchedRun.execute_exact job.setup job.dispatch compare
    (job.original.layout book) (job.original.opening book) (job.original.cap book) bounds
    (job.original.initial book) store localBank
  refine ⟨congrArg (fun pair => (⟨job.original,book,pair⟩ : Executed A T)) exactRun,?_⟩
  have preserved := valid.2
  rw [job.same] at preserved
  exact preserved

/-- Open a job using its indexed entry quotes and retained physical
store, then run its actual typed calendar. -/
def runJob {addr : Addressing T n} {rows : GraphRows g point} (compare : DecidableLE ℝ)
    (addressRoot : Vector Nat d) (job : Job addr rows A r a b) (book : Book A T)
    (store : Storage n ℝ≥0) (index : Tables r d) (valid : IndexedRootForest.Valid addressRoot book index) :
    Executed A T × Storage n ℝ≥0 := by
  let price := IndexedRootForest.quoted compare addressRoot index job.original book
  have within : (NativeSchedule.lowerCut (ArchiveRoot.extrema job.original.handles price).1).Included
      ⟨(ArchiveRoot.extrema job.original.handles price).2,true⟩ := by
    rw [show price=job.original.quote book from IndexedRootForest.quoted_exact compare addressRoot index job.original book valid]
    exact job.original.window_bounds book
  exact runQuoted compare job book store price within

theorem runJob_exact {addr : Addressing T n} {rows : GraphRows g point} (compare : DecidableLE ℝ)
    (addressRoot : Vector Nat d) (job : Job addr rows A r a b) (book : Book A T)
    (store : Storage n ℝ≥0) (index : Tables r d) (valid : IndexedRootForest.Valid addressRoot book index)
    (bank : store.view addr=book.physical.bank) :
    let result := runJob compare addressRoot job book store index valid
    result.1=job.original.run rows book ∧ result.2.view addr=result.1.after.physical.bank :=
  runQuoted_exact compare job book store _ (IndexedRootForest.quoted_exact compare addressRoot index job.original book valid)
    bank _

def advanceIndex (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (entry after : Book A T) (index : Tables r d) (valid : IndexedRootForest.Valid addressRoot entry index)
    (clocked : Clocked entry) (segment : Segment addressRoot entry after) :
    {next : Tables r d // IndexedRootForest.Valid addressRoot after next ∧ Clocked after} := by
  let added := fresh entry.next after.offers
  obtain ⟨offered,routed,nowClocked⟩ := segment.fresh_exact clocked
  refine ⟨NativeArchiveIndex.feedWritten compare addressRoot index added, ⟨?_,?_⟩,nowClocked⟩
  · rw [offered]
    exact NativeArchiveIndex.feedWritten_agrees compare valid.1 added
  · intro o found
    rw [offered] at found
    exact (List.mem_append.mp found).elim (routed o) (valid.2 o)

structure Result (A T : Type*) (r : Nat) (addressRoot : Vector Nat d) (addr : Addressing T n) where
  output : NativeRootForest.Result A T
  index : Tables r d
  store : Storage n ℝ≥0
  correctIndex : IndexedRootForest.Valid addressRoot output.book index
  correctBank : store.view addr = output.book.physical.bank
  clocked : Clocked output.book

/-- Carry the physical bank and scalar quote index through each opened
job. The archive update visits the new prefix written by that job. -/
def runJobs {addr : Addressing T n} (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (sourceFlags : Vector Bool r) :
    (jobs : List (Job addr rows A r a b)) → (book : Book A T) → (index : Tables r d) →
      (store : Storage n ℝ≥0) → IndexedRootForest.Valid addressRoot book index →
      store.view addr=book.physical.bank → Clocked book → Result A T r addressRoot addr
  | [],book,index,store,valid,bank,clocked => ⟨⟨book,[]⟩,index,store,valid,bank,clocked⟩
  | job::later,book,index,store,valid,bank,clocked =>
    if NativeArchiveIndex.enabled sourceFlags index job.indexed.root then
      let current := runJob compare addressRoot job book store index valid
      let correct := runJob_exact compare addressRoot job book store index valid bank
      let segment : Segment addressRoot book current.1.after := by
        rw [correct.1]
        exact job_segment addressRoot rows registered job.original book
      let next := advanceIndex compare addressRoot book current.1.after index valid clocked segment
      let rest := runJobs compare addressRoot rows registered sourceFlags later current.1.after next.val current.2
        next.property.1 correct.2 next.property.2
      ⟨⟨rest.output.book,current.1::rest.output.opened⟩,rest.index,rest.store,
        rest.correctIndex,rest.correctBank,rest.clocked⟩
    else runJobs compare addressRoot rows registered sourceFlags later book index store valid bank clocked

theorem runJobs_exact {addr : Addressing T n} (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (book : Book A T) (index : Tables r d) (store : Storage n ℝ≥0)
    (valid : IndexedRootForest.Valid addressRoot book index) (bank : store.view addr=book.physical.bank)
    (clocked : Clocked book) :
    (runJobs compare addressRoot rows registered (NativeArchiveIndex.seeds r seeds) jobs book index store
      valid bank clocked).output = NativeRootForest.run rows seeds (jobs.map Job.original) book := by
  induction jobs generalizing book index store with
  | nil => rfl
  | cons job later ih =>
    have guard := (NativeArchiveIndex.enabled_exact seeds book valid.1 job.indexed.root).trans
      (congrArg (GraphForest.rootEnabled seeds book) job.indexed.named)
    by_cases active : NativeArchiveIndex.enabled (NativeArchiveIndex.seeds r seeds) index job.indexed.root=true
    · have openRoot : GraphForest.rootEnabled seeds book job.original.id=true := guard.symm.trans active
      let current := runJob compare addressRoot job book store index valid
      have correct := runJob_exact compare addressRoot job book store index valid bank
      have segment : Segment addressRoot book current.1.after := by
        rw [correct.1]
        exact job_segment addressRoot rows registered job.original book
      let next := advanceIndex compare addressRoot book current.1.after index valid clocked segment
      have rest := ih current.1.after next.val current.2 next.property.1 correct.2 next.property.2
      simp only [runJobs,active,ite_true,List.map_cons,NativeRootForest.run,openRoot]
      rw [rest,correct.1]
    · have cold : ¬GraphForest.rootEnabled seeds book job.original.id=true := fun e => active (guard.trans e)
      simpa [runJobs,NativeRootForest.run,active,cold] using ih book index store valid bank clocked

/-- Build the seed flags, archive index, and physical store once. Later
jobs retain those structures and update them from actual writes. -/
def run (addr : Addressing T n) (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (book : Book A T)
    (routed : RoutedArchive addressRoot book.offers) (clocked : Clocked book) : Result A T r addressRoot addr :=
  runJobs compare addressRoot rows registered (NativeArchiveIndex.seeds r seeds) jobs book
    (NativeArchiveIndex.build compare r addressRoot book.offers) (Storage.load addr book.physical.bank)
    ⟨NativeArchiveIndex.build_agrees compare r addressRoot book.offers,routed⟩ (Storage.load_view ..) clocked

theorem run_exact (addr : Addressing T n) (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (book : Book A T)
    (routed : RoutedArchive addressRoot book.offers) (clocked : Clocked book) :
    (run addr compare addressRoot rows registered seeds jobs book routed clocked).output =
      NativeRootForest.run rows seeds (jobs.map Job.original) book :=
  runJobs_exact compare addressRoot rows registered seeds jobs book _ _ _ _ clocked

theorem run_initial_exact (addr : Addressing T n) (compare : DecidableLE ℝ) (addressRoot : Vector Nat d)
    (rows : GraphRows g point) (registered : RegisteredRows addressRoot rows) (seeds : List Nat)
    (jobs : List (Job addr rows A r a b)) (source : T) :
    (run addr compare addressRoot rows registered seeds jobs (GraphForest.initial source)
      (by simp [RoutedArchive,GraphForest.initial]) (by simp [Clocked,GraphForest.initial])).output =
      NativeRootForest.run rows seeds (jobs.map Job.original) (GraphForest.initial source) :=
  run_exact addr compare addressRoot rows registered seeds jobs _ _ _

end UndirectedSSSP.NativePatchedForest
