import NativeCopiedSourceStar
import NativeUnitBlock
import CertifiedLabels
import Mathlib.Logic.Equiv.Fin.Basic

/-! A fixed relaxation schedule on the unit-block geometry. In each round,
every vertex fires one hard copy. A copied original edge may write to a
later root. The schedule and its registration depend only on the input.
Distance order selects the useful callbacks in the correctness proof. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedRounds

open scoped NNReal
open NativeCopiedRows (Copy Registered)
open NativeCopiedReceipts (Callback Local Observed compiled finalBook)
open NativeCopiedSourceStar (leafJob leaf_covers)
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask sourceMask)
open OriginalOutput (Incident IsDistance)
open NativeRoles (Edges Table)
open PhysicalBusiness (Body)
open ProxyCalendar (Fire)

variable {n m b : Nat}

abbrev Slots (h : Nat) := h + 1
abbrev Roots (h : Nat) := Slots h * h

def hard (v : Fin n) (slot : Fin (Slots n)) : Copy n (Slots n) := ⟨⟨v,.hard⟩,slot⟩

def rootId (a : Copy n (Slots n)) : Fin (Roots n) := finProdFinEquiv (a.slot,a.site)

def atRoot (i : Fin (Roots n)) : Copy n (Slots n) :=
  let pair := finProdFinEquiv.symm i
  hard pair.2 pair.1

@[simp] theorem atRoot_hard (v : Fin n) (slot : Fin (Slots n)) : atRoot (rootId (hard v slot)) = hard v slot := by
  simp [atRoot,rootId,hard,Copy.site]

theorem earlier {u v : Fin n} {i j : Fin (Slots n)} (round : i < j) :
    rootId (hard u i) < rootId (hard v j) := by
  change u.val+n*i.val < v.val+n*j.val
  have bound := Nat.mul_le_mul_left n (show i.val+1 ≤ j.val from round)
  rw [Nat.mul_succ] at bound
  have := u.isLt
  omega

def placement (n : Nat) : NativeCopiedRows.Placement n (Slots n) :=
  ⟨fun a => decide (a.role.role = .hard),fun a => (rootId a).val,fun a => (rootId a).val⟩

def forward {edges : Edges n m} (row : Registered edges (Slots n)) : Bool :=
  decide (rootId row.tail < rootId row.head)

private def oneJob (cache : Table n b) (i : Fin (Roots n)) : NativeCopiedForest.Job n (Slots n) (Roots n) :=
  ⟨leafJob cache (placement n) (atRoot i) i.val,i,rfl⟩

private def jobs (cache : Table n b) := (List.finRange (Roots n)).map (oneJob cache)

private theorem ordered (cache : Table n b) : ((jobs cache).map IndexedRootForest.Job.original).Pairwise
    (fun a b => a.id < b.id) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_finRange _

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

def layout (q : mask.Quotient) (params : Parameters) :
    NativeCopiedSolve.Layout q params (Slots q.addresses.size) (Roots q.addresses.size) where
  sourceSlot := 0
  placement := placement _
  permits := forward
  seeds := List.range (Roots q.addresses.size)
  jobs := jobs (NativeRoles.table (geometry q params))
  templates := by
    intro job mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact NativeCopiedForest.templates_ports _ _ _ _ _

private abbrev native (q : mask.Quotient) (params : Parameters) :=
  let plan := layout q params
  NativeRootForest.run (compiled plan) plan.seeds (plan.jobs.map IndexedRootForest.Job.original)
    (GraphForest.initial plan.source)

private structure Visit (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters)
    (a : Copy q.addresses.size (Slots q.addresses.size)) where
  execution : NativeRootForest.Executed (Copy q.addresses.size (Slots q.addresses.size))
    (Copy q.addresses.size (Slots q.addresses.size))
  opened : execution ∈ (native q params).opened
  record : Fire × Body (Copy q.addresses.size (Slots q.addresses.size))
  sampled : record ∈ (finalBook compare (layout q params)).samples
  address : record.1.address = a.index.val
  fired : record.1 ∈ execution.fires
  root : execution.job.id = (rootId a).val

private theorem visit (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters)
    (v : Fin q.addresses.size) (slot : Fin (Slots q.addresses.size)) :
    Nonempty (Visit compare q params (hard v slot)) := by
  let plan := layout q params
  let cache := NativeRoles.table (geometry q params)
  let rows := compiled plan
  let list := plan.jobs.map IndexedRootForest.Job.original
  let start := GraphForest.initial (A := Copy q.addresses.size (Slots q.addresses.size)) plan.source
  let i := rootId (hard v slot)
  let job := (oneJob cache i).original
  have member : job ∈ list := List.mem_map.mpr ⟨oneJob cache i,
    List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩
  have enabled : GraphForest.rootEnabled plan.seeds (native q params).book job.id = true :=
    (GraphActivation.enabled_iff ..).mpr (.inl (List.mem_range.mpr i.isLt))
  obtain ⟨r,opened,same⟩ := NativeRootForest.activated rows plan.seeds list (ordered cache) start job member enabled
  have origin := NativeRootForest.entered rows plan.seeds list start r opened
  let execution := job.run rows r.before
  have actual : execution ∈ (native q params).opened := by
    change job.run rows r.before ∈ _
    rw [← same,← origin.2.1]
    exact opened
  have sound := (NativeRootForest.run_sound rows plan.seeds list start
    (PhysicalBusiness.initial_sound _ _ _ plan.source rfl)).2 execution actual |>.1
  obtain ⟨o,stored,_⟩ := leaf_covers cache (placement _) (atRoot i) i.val rows r.before (atRoot i) rfl
  have reading := NativeEntryRelease.reading_archived rows plan.seeds list start execution actual o stored
  obtain ⟨logged,_,eq,info,_⟩ := NativeRootForest.observed rows plan.seeds list start actual sound reading
  have handle : logged.handle = atRoot i := (Option.some.inj info.assigned).symm
  have present : (logged.reading.event,logged.snapshot) ∈ (finalBook compare plan).samples :=
    (NativeCopiedReceipts.finalBook_eq compare plan).symm ▸ info.sample
  refine ⟨⟨execution,actual,_,present,?_,List.mem_map.mpr ⟨o.reading,reading,congrArg NativeSchedule.Reading.event eq.symm⟩,rfl⟩⟩
  change logged.reading.event.address = _
  rw [info.template]
  change logged.handle.index.val = _
  rw [handle,atRoot_hard]

private theorem before {compare : DecidableLE ℝ} {q : mask.Quotient} {params : Parameters}
    {a b : Copy q.addresses.size (Slots q.addresses.size)}
    (x : Visit compare q params a) (y : Visit compare q params b) (earlier : rootId a < rootId b) :
    x.record.1.serial < y.record.1.serial := by
  let plan := layout q params
  apply NativeRootReceipts.cross_serial (compiled plan) plan.seeds (plan.jobs.map IndexedRootForest.Job.original)
    (ordered _) (GraphForest.initial plan.source) x.opened y.opened _ x.fired y.fired
  rw [x.root,y.root]
  exact earlier

private theorem emit {compare : DecidableLE ℝ} {q : mask.Quotient} {params : Parameters}
    (marked : ∀ x, ((NativeRoles.table (geometry q params)).get x).hard = true)
    {u v : Fin q.addresses.size} {a b : Fin (Slots q.addresses.size)} (i : Fin q.packed.size)
    (edge : Incident (NativeSelectedPaths.graph q.numerical) i u ((HardeningPipeline.edges q.numerical).get i).weight v)
    (writer : Visit compare q params (hard u a)) (later : rootId (hard u a) < rootId (hard v b))
    {p : ℝ≥0} (read : writer.record.2.direct (hard u a) = some p) :
    DirectReceipts.Written (compiled (layout q params)) writer.record (hard v b) .direct
      (p + ((HardeningPipeline.edges q.numerical).get i).weight) := by
  let edges := HardeningPipeline.edges q.numerical
  let cache := NativeRoles.table (geometry q params)
  let op := NativeRoles.attach edges i u v edge ⟨.hard,.direct ⟨u,.hard⟩⟩ ⟨.hard,.write .direct⟩
  let ops := NativeRoles.operations edges cache params.guard
  have registered : op ∈ ops := (NativeRoles.exterior_hard_target cache params.guard i edge (marked v)
    (NativeRoles.exterior_hard_source _ _ (marked u))).1
  obtain ⟨idx,h,atIndex⟩ := List.mem_iff_getElem.mp registered
  let row : Registered edges (Slots q.addresses.size) := ⟨idx,op,a,b,a⟩
  have chosen : row ∈ NativeCopiedRows.register ops (placement _) forward := by
    apply (NativeCopiedRows.register_exact ..).mpr
    refine ⟨List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem h).trans (congrArg some atIndex)),
      rfl,rfl,?_,decide_eq_true later⟩
    exact decide_eq_true rfl
  have callback : Callback (placement _) row writer.record p :=
    .direct ⟨u,.hard⟩ rfl rfl writer.address.symm read
  exact callback.written chosen (order := .direct) rfl

/-- This is the number of scheduled singleton jobs on the positive quotient. -/
theorem job_count (q : mask.Quotient) (params : Parameters) :
    (layout q params).jobs.length = (q.addresses.size+1)*q.addresses.size := by
  simp [layout,jobs,Roots,Slots]

private theorem leaf_fires {c : Nat} (cache : Table n b) (placed : NativeCopiedRows.Placement n c)
    (ticket : Copy n c) (root : Nat) {edges : Edges n m} (rows : NativeCopiedForest.Rows (c := c) edges)
    (book : ClosedPhysicalRoot.Book (Copy n c) (Copy n c)) :
    ((leafJob cache placed ticket root).run rows book).fires.length = 1 := by
  let job := leafJob cache placed ticket root
  have inside := job.initial_key_inside book (.vertex true) ticket rfl
  rw [NativeRootForest.Executed.fires,List.length_map]
  change (NativeSchedule.run (.leaf true (job.window_bounds book)
    (NativePhysicalCalendar.leafAction job.location rows (.vertex true) ticket (fun _ => job.cap book)))
    book.next (job.initial book)).2.length = 1
  let state := job.initial book
  let f := ClosedPhysicalRoot.event job.location.ports ticket (state.machine.key ticket) book.next
  have pending : (NativePhysicalCalendar.leafAction job.location rows (.vertex true) ticket (fun _ => job.cap book)).pending (job.initial book) = some f := rfl
  have within : NativeSchedule.Contains (job.opening book) (job.cap book) f.key := inside
  simp only [NativeSchedule.run, pending,ite_eq_left within,List.length_cons,List.length_nil]
private theorem counted {edges : Edges n m} (cache : Table n b) (rows : NativeCopiedForest.Rows (c := Slots n) edges)
    (ids : List (Fin (Roots n))) (book : ClosedPhysicalRoot.Book (Copy n (Slots n)) (Copy n (Slots n))) :
    let output := NativeRootForest.run rows (List.range (Roots n)) (ids.map (fun i => (oneJob cache i).original)) book
    output.opened.length = ids.length ∧ (output.opened.flatMap NativeRootForest.Executed.fires).length = ids.length := by
  induction ids generalizing book with
  | nil => exact ⟨rfl,rfl⟩
  | cons i tail ih =>
    let j := (oneJob cache i).original
    have enabled : GraphForest.rootEnabled (List.range (Roots n)) book j.id = true :=
      (GraphActivation.enabled_iff ..).mpr (.inl (List.mem_range.mpr i.isLt))
    have one : (j.run rows book).fires.length = 1 := leaf_fires cache (placement _) (atRoot i) i.val rows book
    obtain ⟨opened,fires⟩ := ih (j.run rows book).after
    dsimp only
    rw [List.map_cons,NativeRootForest.run,ite_eq_left enabled]
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    exact ⟨congrArg Nat.succ opened,by rw [one,fires,Nat.add_comm]⟩

/-- The measured executor opens every scheduled root and issues exactly
one physical callback there. Both counts come from its execution records. -/
theorem execution_counts (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters) :
    let output := (NativeCopiedSolve.run compare (layout q params)).result.output
    output.opened.length = (q.addresses.size+1)*q.addresses.size ∧
      (output.opened.flatMap NativeRootForest.Executed.fires).length = (q.addresses.size+1)*q.addresses.size := by
  dsimp only
  unfold NativeCopiedSolve.run
  rw [NativeCopiedForest.start_exact]
  simpa only [layout,jobs,List.map_map,Function.comp_def,List.length_finRange,Roots,Slots] using
    counted (NativeRoles.table (geometry q params)) (compiled (layout q params)) (List.finRange (Roots q.addresses.size))
      (GraphForest.initial (layout q params).source)

private def priceSlot (s : Fin n) (label : Fin n → ℝ≥0) (v : Fin n) : Fin (Slots n) :=
  if v = s then 0 else ⟨NativeGrouping.number label v+1,Nat.succ_lt_succ (NativeGrouping.number_bound label v)⟩

private theorem laterSlot (s : Fin n) (label : Fin n → ℝ≥0) {u v : Fin n}
    (away : v ≠ s) (tight : label u < label v) : priceSlot s label u < priceSlot s label v := by
  by_cases fromSource : u = s
  · subst u
    simp [priceSlot,away,Fin.lt_def]
  · have increasing : decide (NativeGrouping.number label u < NativeGrouping.number label v) = true :=
      ((NativeGrouping.embedding label).compares u v).trans ((NativeGrouping.before_eq_true label u v).mpr (.inl tight))
    simpa [priceSlot,fromSource,away,Fin.lt_def] using of_decide_eq_true increasing

/-- All hard vertices receive their correct price at a real callback and
at the same full address in the final copied forest. -/
theorem local_receipts (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters)
    (unit : params.block = 1) :
    ∃ label, Local (compiled (layout q params)) (finalBook compare (layout q params)) q.source
      (geometry q params).owner.get label := by
  let plan := layout q params
  let edges := HardeningPipeline.edges q.numerical
  let label := fun v => (NativeGroupedSolve.covered q v).choose
  have metric v : IsDistance (OriginalRows.graph edges) q.source v (label v) :=
    (NativeGroupedSolve.covered q v).choose_spec
  have potential : NativeCopiedReceipts.Potential edges q.source label :=
    ⟨le_antisymm ((metric q.source).2 _ .nil) zero_le,fun {_ v _ _} edge =>
      (metric v).2 _ ((metric _).1.snoc edge trivial)⟩
  have positive i : 0 < (edges.get i).weight := by
    simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  let slot := priceSlot q.source label
  let seen v := (visit compare q params v (slot v)).some
  have paid (v : Fin q.addresses.size) :
      (seen v).record.2.direct (hard v (slot v)) = some (label v) ∧
      (v ≠ q.source → Observed (compiled plan) (finalBook compare plan) (hard v (slot v)) .direct (label v)) := by
    have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) label)
    induction v using wf.induction with
    | h v prior =>
      by_cases source : v = q.source
      · subst v
        have target : hard q.source (slot q.source) = plan.source := by
          have zero : slot q.source = 0 := by simp [slot,priceSlot]
          rw [zero]
          rfl
        refine ⟨?_,fun no => (no rfl).elim⟩
        have seeded := (NativeCopiedReceipts.source_read compare plan).2 _ (seen q.source).sampled
        exact (congrArg (seen q.source).record.2.direct target).trans (seeded.trans (congrArg some potential.source.symm))
      · obtain ⟨u,i,edge,_,tight⟩ := NativeCopiedSourceStar.predecessor metric positive source
        have smaller : label u < label v := tight ▸ lt_add_of_pos_right _ (positive i)
        have next := earlier (u := u) (v := v) (laterSlot q.source label source smaller)
        have written : DirectReceipts.Written (compiled plan) (seen u).record (hard v (slot v)) .direct (label v) :=
          tight ▸ emit (NativeUnitBlock.hard q params unit) i edge (seen u) next (prior u smaller).1
        have read := NativeCopiedReceipts.read_after compare plan potential (seen u).sampled (seen v).sampled
          (before (seen u) (seen v) next) written
        exact ⟨read,fun _ => ⟨(seen u).record,(seen u).sampled,written⟩⟩
  refine ⟨label,potential,fun v away _ => ⟨slot v,(paid v).2 away⟩,?_⟩
  intro v j owned
  rw [NativeUnitBlock.unowned q params unit v] at owned
  contradiction

theorem finish_checked (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters)
    (unit : params.block = 1) : OutputChecker.check (NativeCopiedSolve.finish compare (layout q params)) s = true := by
  obtain ⟨_,cert⟩ := local_receipts compare q params unit
  exact NativeCopiedReceipts.checked compare _ cert

/-- Fix the unit geometry once for the all-input comparison baseline. -/
def parameters : Parameters := ⟨1,1,by decide,by decide,1,1,1,1,fun _ => 0⟩

def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (compare : DecidableLE ℝ) : OutputChecker.Arrays n m ℝ≥0 :=
  let q := (sourceMask es s).quotient
  NativeCopiedSolve.finish compare (layout q parameters)

/-- No compiler, layout, distance, graph-shape, or receipt argument is
required to run and check the copied solver on an original input. -/
theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (compare : DecidableLE ℝ) :
    OutputChecker.check (solve es s compare) s = true :=
  finish_checked compare (sourceMask es s).quotient parameters rfl

/-- The complete original-vertex label vector agrees with the reference,
including all unreachable entries and ties between shortest walks. -/
theorem labels_eq_reference (es : InputEdges n m ℝ≥0) (s : Fin n) (compare : DecidableLE ℝ) :
    (solve es s compare).labels = (OriginalSSSP.solve es s).labels :=
  OriginalSSSP.checked_labels_eq_reference _ s (solve_checked es s compare)

/-- Every finite label is an original shortest distance and has an
attaining tree walk along the returned original input edge identifiers. -/
theorem solve_exact (es : InputEdges n m ℝ≥0) (s v : Fin n) (compare : DecidableLE ℝ) {d : ℝ≥0}
    (stored : (solve es s compare).labels.get v = some d) :
    IsDistance (OriginalRows.graph es) s v d ∧
      OriginalOutput.Walk (OriginalRows.graph es) (OriginalOutput.UsesParent (solve es s compare).output) s v d :=
  OutputChecker.exact_when_true _ s v d (solve_checked es s compare) stored

theorem solve_unreachable (es : InputEdges n m ℝ≥0) (s v : Fin n) (compare : DecidableLE ℝ) :
    (solve es s compare).labels.get v = none ↔ ¬ OriginalOutput.Reachable (OriginalRows.graph es) s v :=
  (OutputChecker.sound _ _ (solve_checked es s compare)).unreachable_iff v

end UndirectedSSSP.NativeCopiedRounds
