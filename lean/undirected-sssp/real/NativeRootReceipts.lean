import NativeRootForest
import DirectReceipts

/-! Native forest roots share the usual original-edge write history. Exact
reads at strictly later callbacks follow from the same book invariant used
by the root-wide reference sweep. -/

noncomputable section

namespace UndirectedSSSP.NativeRootReceipts

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Clock Cut)
open NativeSchedule (Plan)
open NativePhysicalCalendar (Addressing State)
open NativeRootForest (Job Executed)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (Body GraphRows Order)
open OriginalOutput (Graph IsDistance)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : Graph V ℝ≥0 Id} {point : T → V}

private theorem licensed {tree sub : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (P : Book A T → Prop)
    (preserve : ∀ cuts a key book, P book → P (ClosedPhysicalRoot.work loc.ports rows cuts a key book).1)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T tree) sub lo hi) (embed : Site sub → Site tree)
    (lift : (Site sub → Cut ℝ) → Site tree → Cut ℝ) :
    ScalarExecution.Licensed (fun before _ after => P before.book → P after.book)
      (NativePhysicalCalendar.decorate loc rows plan embed lift) := by
  induction plan with
  | skip => trivial
  | choose _ _ ih => exact fun s => ih s embed lift
  | @leaf mark lo hi valid old =>
    cases found : loc.handle (embed (.vertex mark)) with
    | none => simp only [NativePhysicalCalendar.decorate,found,ScalarExecution.Licensed]
    | some a =>
      simp only [NativePhysicalCalendar.decorate,found,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro state f eligible serial before
      change P (NativePhysicalCalendar.act loc rows _ a _ _ state).book
      rw [NativePhysicalCalendar.act_book]
      exact preserve _ _ _ _ before
  | cell _ _ _ il ir => exact ⟨il _ _,ir _ _⟩
  | within _ _ _ ih => exact ih embed lift
  | next _ _ _ il ir => exact ⟨il embed lift,ir embed lift⟩

omit [DecidableEq A] [DecidableEq T] in
private theorem chain_preserves {tree : MarkTree.Tree ℝ} (P : Book A T → Prop) {n : Nat} {a b : State A T tree} {xs}
    (trace : ScalarExecution.Chain (fun before _ after => P before.book → P after.book) n a xs b)
    (initial : P a.book) : P b.book := by
  induction trace with
  | nil => exact initial
  | cons _ step _ ih => exact ih (step initial)

private theorem preserves_job (job : Job A T) (rows : GraphRows g point) (P : Book A T → Prop)
    (step : ∀ cuts a key book, P book → P (ClosedPhysicalRoot.work job.location.ports rows cuts a key book).1)
    (book : Book A T) (before : P book) : P (job.run rows book).after := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let plan := NativePhysicalCalendar.decorate job.location rows template id id
  have chain := ScalarExecution.executed (fun first _ last => P first.book → P last.book)
    plan (licensed job.location rows P step template id id) book.next (job.initial book)
  exact chain_preserves P chain before

/-- A shared book invariant that holds after one actual closed-root work
continues through every selected callback of the native forest. -/
theorem preserves (rows : GraphRows g point) (P : Book A T → Prop) (seeds : List Nat) (jobs : List (Job A T))
    (step : ∀ j ∈ jobs, ∀ cuts a key book, P book → P (ClosedPhysicalRoot.work j.location.ports rows cuts a key book).1)
    (book : Book A T) (before : P book) : P (NativeRootForest.run rows seeds jobs book).book := by
  induction jobs generalizing book with
  | nil => exact before
  | cons job rest ih =>
    unfold NativeRootForest.run
    have later (j : Job A T) (h : j ∈ rest) := step j (List.mem_cons_of_mem _ h)
    split
    · exact ih later _ (preserves_job job rows P (step job (List.mem_cons_self ..)) book before)
    · exact ih later book before

theorem history (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T)
    (prior : DirectReceipts.History rows book) : DirectReceipts.History rows (NativeRootForest.run rows seeds jobs book).book :=
  preserves rows (DirectReceipts.History rows) seeds jobs
    (fun job _ => DirectReceipts.commit job.location.ports rows) book prior

theorem honest (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T)
    (src : V) (prior : DirectReceipts.Honest g src point book) :
    DirectReceipts.Honest g src point (NativeRootForest.run rows seeds jobs book).book :=
  preserves rows (DirectReceipts.Honest g src point) seeds jobs
    (fun job _ => DirectReceipts.commit_honest job.location.ports rows src) book prior

private theorem before_extends (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T) :
    ∀ run ∈ (NativeRootForest.run rows seeds jobs book).opened, GraphActivation.Extension book run.before := by
  induction jobs generalizing book with
  | nil => simp [NativeRootForest.run]
  | cons first rest ih =>
    unfold NativeRootForest.run
    split
    · intro r seen
      rcases List.mem_cons.mp seen with rfl | tail
      · exact GraphActivation.Extension.refl _
      · exact (first.origin rows book).1.trans (ih (first.run rows book).after r tail)
    · exact ih book

private theorem intervals (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (book : Book A T) :
    ∀ early ∈ (NativeRootForest.run rows seeds jobs book).opened,
      ∀ late ∈ (NativeRootForest.run rows seeds jobs book).opened,
        early.job.id < late.job.id → early.after.next ≤ late.before.next := by
  induction jobs generalizing book with
  | nil => simp [NativeRootForest.run]
  | cons first rest ih =>
    unfold NativeRootForest.run
    split
    · intro early he late hl before
      rcases List.mem_cons.mp he with rfl | fromRest
      · rcases List.mem_cons.mp hl with rfl | tail
        · exact False.elim (Nat.lt_irrefl _ before)
        · exact (before_extends rows seeds rest (first.run rows book).after late tail).next
      · rcases List.mem_cons.mp hl with rfl | tail
        · have earlierJob := (NativeRootForest.entered rows seeds rest (first.run rows book).after early fromRest).1
          have order := (List.pairwise_cons.mp ordered).1 early.job earlierJob
          exact False.elim (Nat.lt_asymm before order)
        · exact ih ordered.tail (first.run rows book).after early fromRest late tail before
    · exact ih ordered.tail book

private theorem record_serials (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T)) (book : Book A T)
    {log : Executed A T} (seen : log ∈ (NativeRootForest.run rows seeds jobs book).opened) :
    NativeSchedule.Serial log.before.next log.fires ∧ log.after.next = log.before.next + log.fires.length := by
  have origin := (NativeRootForest.entered rows seeds jobs book log seen).2.1
  rw [origin]
  simpa only [Job.run,Executed.fires,List.length_map] using log.job.serials rows log.before

/-- The ordered actual native forest gives strict callback precedence
between distinct earlier and later roots. -/
theorem cross_serial (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (book : Book A T)
    {early late : Executed A T} (seenEarly : early ∈ (NativeRootForest.run rows seeds jobs book).opened)
    (seenLate : late ∈ (NativeRootForest.run rows seeds jobs book).opened)
    (rootOrder : early.job.id < late.job.id) {x y : Fire} (h₁ : x ∈ early.fires) (h₂ : y ∈ late.fires) :
    x.serial < y.serial := by
  have first := record_serials rows seeds jobs book seenEarly
  have second := record_serials rows seeds jobs book seenLate
  have bound := (first.1.range x h₁).2
  rw [← first.2] at bound
  exact bound.trans_le ((intervals rows seeds jobs ordered book early seenEarly late seenLate rootOrder).trans
    (second.1.range y h₂).1)

/-- On any later actual sample, a previously registered shortest original
write is read at exactly its registered physical value. -/
theorem exact_later (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (src : V) (source : T) (atSource : point source = src) (writer receiver : Fire × Body T)
    (sent : writer ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book.samples)
    (seen : receiver ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book.samples)
    (beforeReceiver : writer.1.serial < receiver.1.serial) (y : T) (order : Order) (d : ℝ≥0)
    (row : DirectReceipts.Written rows writer y order d) (best : IsDistance g src (point y) d) :
    ExteriorWrites.slot receiver.2 order y = some d := by
  let start : Book A T := GraphForest.initial source
  have before : DirectReceipts.History rows start := ⟨fun _ h => by contradiction,
    fun _ h => by contradiction,fun _ h => by contradiction⟩
  have valid : DirectReceipts.Honest g src point start :=
    ⟨PhysicalBusiness.initial_sound g src point source atSource,fun _ h => by contradiction⟩
  have recorded := (history rows seeds jobs start before).thenRead writer sent receiver seen beforeReceiver y order d row
  exact ExteriorWrites.exact_slot ((honest rows seeds jobs start src valid).2 receiver seen) order best recorded

/-- A named physical write from one visited root gives its exact raw value
at an observed callback of a later root. The same proof covers the
separate direct, receipt, and exterior slots. -/
theorem exact_cross_root (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (src : V) (source : T) (atSource : point source = src)
    {early late : Executed A T}
    (seenEarly : early ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (seenLate : late ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).opened)
    (rootOrder : early.job.id < late.job.id) (writer receiver : Fire × Body T)
    (earlyFire : writer.1 ∈ early.fires) (lateFire : receiver.1 ∈ late.fires)
    (sent : writer ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book.samples)
    (seen : receiver ∈ (NativeRootForest.run rows seeds jobs (GraphForest.initial source)).book.samples)
    (y : T) (order : Order) (d : ℝ≥0) (row : DirectReceipts.Written rows writer y order d)
    (best : IsDistance g src (point y) d) : ExteriorWrites.slot receiver.2 order y = some d :=
  exact_later rows seeds jobs src source atSource writer receiver sent seen
    (cross_serial rows seeds jobs ordered (GraphForest.initial source) seenEarly seenLate rootOrder earlyFire lateFire)
    y order d row best

end UndirectedSSSP.NativeRootReceipts
