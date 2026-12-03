import NativeEntryRelease
import NativeExteriorWriters

/-! A strict paid barrier in a shared job gives a physical serial
precedence between logged observations, hence an exact receipt. -/

noncomputable section

namespace UndirectedSSSP.NativeJobChronology

open scoped NNReal
open NativeRootForest (Job Executed)
open NativePhysicalCalendar (Sample)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows Body Order)
open ProxyCalendar.ObservedForest (Nonnegative barrier)
open OriginalOutput (IsDistance)

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- Actual opened roots retain a unique dependent record at each
identifier. This relies on the executed ordered job list. -/
theorem opened_unique (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (book : Book A T)
    {r q : Executed A T} (first : r∈(NativeRootForest.run rows seeds jobs book).opened)
    (second : q∈(NativeRootForest.run rows seeds jobs book).opened) (same : r.job.id = q.job.id) : r=q := by
  induction jobs generalizing book r q with
  | nil => contradiction
  | cons job tail ih =>
    have sorted := List.pairwise_cons.mp ordered
    by_cases opened : GraphForest.rootEnabled seeds book job.id = true
    · let record := job.run rows book
      have x : r ∈ record :: (NativeRootForest.run rows seeds tail record.after).opened := by
        simpa only [NativeRootForest.run,opened,ite_true] using first
      have y : q ∈ record :: (NativeRootForest.run rows seeds tail record.after).opened := by
        simpa only [NativeRootForest.run,opened,ite_true] using second
      rcases List.mem_cons.mp x with rfl | prior
      · rcases List.mem_cons.mp y with rfl | later
        · rfl
        · have appear := (NativeRootForest.entered rows seeds tail record.after q later).1
          exact False.elim ((Nat.ne_of_lt (sorted.1 q.job appear)) same)
      · rcases List.mem_cons.mp y with rfl | later
        · have appear := (NativeRootForest.entered rows seeds tail record.after r prior).1
          exact False.elim ((Nat.ne_of_lt (sorted.1 r.job appear)) same.symm)
        · exact ih sorted.2 record.after prior later same
    · exact ih sorted.2 book
        (by simpa only [NativeRootForest.run,opened,Bool.false_eq_true,ite_false] using first)
        (by simpa only [NativeRootForest.run,opened,Bool.false_eq_true,ite_false] using second) same

/-- A paid strict margin forces the receiver to observe its key after
the writer in this actual native job. -/
theorem earlier_of_barrier (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (book : Book A T) (r : Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs book).opened)
    (nonnegative : Nonnegative r.job.tree) {writer receiver : Sample A T r.job.tree}
    (recordedWriter : writer ∈ r.samples) (recordedReceiver : receiver ∈ r.samples)
    (strict : writer.reading.event.key + barrier writer.reading.address receiver.reading.address <
      receiver.reading.event.key) :
    writer.reading.event.serial < receiver.reading.event.serial := by
  let plan := NativePhysicalCalendar.compile r.job.location rows (r.job.layout r.before)
    (r.job.opening r.before) (r.job.cap r.before) (r.job.window_bounds r.before)
  let start := r.job.initial r.before
  have actual := NativeEntryRelease.executed_result rows seeds jobs book r opened
  have x := NativeEntryRelease.reading_archived rows seeds jobs book r opened writer recordedWriter
  have y := NativeEntryRelease.reading_archived rows seeds jobs book r opened receiver recordedReceiver
  change writer.reading ∈ r.result.2 at x
  change receiver.reading ∈ r.result.2 at y
  rw [actual] at x y
  by_contra! past
  exact (not_le_of_gt strict) (NativeChronology.already_fired plan nonnegative r.before.next start x y past)

theorem same_root_exact (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (src : V) (source : T) (atSource : point source = src)
    (r : Executed A T) (opened : r ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (nonnegative : Nonnegative r.job.tree) {writer receiver : Sample A T r.job.tree}
    (recordedWriter : writer ∈ r.samples) (recordedReceiver : receiver ∈ r.samples)
    (loggedWriter : (writer.reading.event,writer.snapshot) ∈
      (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book.samples)
    (loggedReceiver : (receiver.reading.event,receiver.snapshot) ∈
      (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book.samples)
    (strict : writer.reading.event.key + barrier writer.reading.address receiver.reading.address <
      receiver.reading.event.key)
    (target : T) (lane : Order) (d : ℝ≥0)
    (write : DirectReceipts.Written rows (writer.reading.event,writer.snapshot) target lane d)
    (best : IsDistance g src (point target) d) :
    ExteriorWrites.slot receiver.snapshot lane target = some d :=
  NativeRootReceipts.exact_later rows seeds jobs src source atSource _ _ loggedWriter loggedReceiver
    (earlier_of_barrier rows seeds jobs _ r opened nonnegative recordedWriter recordedReceiver strict) target lane d write best

end UndirectedSSSP.NativeJobChronology
