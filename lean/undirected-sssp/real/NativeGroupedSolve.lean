import NativeQuotient
import NativeDemandPrices
import NativeGeometryFacts

/-! Input and output of the grouped native execution. The layout
is compiled on the actual positive quotient; true distances occur
only in its correctness certificate. -/

noncomputable section

namespace UndirectedSSSP.NativeGroupedSolve

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask sourceMask)
open NativeSelectedPaths (Context CoversSite graph hard)
open NativeDemandPrices (Deadline)
open OriginalOutput (IsDistance)

variable {n m : Nat}

structure Parameters where
  block : Nat
  half : Nat
  blockPositive : 0<block
  halfPositive : 0<half
  candidate : ℝ≥0
  comparable : ℝ≥0
  guard : ℝ≥0
  envelopeDenominator : ℝ
  floor : ℝ≥0 → ℝ≥0

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

theorem positive (q : mask.Quotient) : ∀ i, 0<(q.numerical i).cost :=
  fun i => pos_iff_ne_zero.mpr (q.numerical_nonzero i)

def prepared (q : mask.Quotient) (params : Parameters) :=
  OriginalMarks.prepare q.numerical q.numerical_connected q.source params.block params.blockPositive

def geometry (q : mask.Quotient) (params : Parameters) :=
  HardeningPipeline.geometry (prepared q params) (positive q)
    params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard params.floor

structure Layout {q : mask.Quotient} {params : Parameters} (C : Context (geometry q params)) : Prop where
  sourceSeed : C.placed.root (hard q.source) ∈ C.seeds
  sourceCover : CoversSite C (hard q.source)
  sourceForce : ∀ job ∈ C.jobs, ∀ book, job.force book (hard q.source)≤0
  paid : ∀ (dist : Fin q.addresses.size → ℝ≥0)
    (metric : ∀ v, IsDistance (graph q.numerical) q.source v (dist v)),
    NativeSeenPrices.Calibrated C dist metric ∧
      ∃ deadlines : Deadline (g := geometry q params) dist, NativeDemandPrices.Local C dist deadlines

theorem covered (q : mask.Quotient) :
    ∀ v, ∃ d, IsDistance (graph q.numerical) q.source v d := by
  let ref := NativeQuotient.input q (fun v => decide (v=q.source))
  intro v
  obtain ⟨d,found,_⟩ := ref.label_covered v
  exact ⟨d,OriginalSSSP.exact_label found⟩

def labels {q : mask.Quotient} {params : Parameters} (C : Context (geometry q params)) :
    Vector (Option ℝ≥0) q.addresses.size :=
  Vector.ofFn C.answer

/-- The compiled job forest can use the same original-index recovery for
every input size, including zero contractions and unreachable vertices. -/
def finish {q : mask.Quotient} {params : Parameters} (C : Context (geometry q params)) :
    OutputChecker.Arrays n m ℝ≥0 :=
  NativeQuotient.finish q (labels C)

theorem checked {q : mask.Quotient} {params : Parameters} (C : Context (geometry q params))
    (layout : Layout C) : OutputChecker.check (finish C) s = true := by
  let dist := fun v => (covered q v).choose
  have metric v : IsDistance (graph q.numerical) q.source v (dist v) := (covered q v).choose_spec
  obtain ⟨calibration,deadlines,steps⟩ := layout.paid dist metric
  let g := geometry q params
  have owners (v : Fin q.addresses.size) : g.owner.get v=none ↔ g.stage.hard.get v=true :=
    NativeGeometryWords.owners_exact (prepared q params) (positive q) params.blockPositive params.half
      params.halfPositive params.candidate params.comparable params.guard params.envelopeDenominator params.floor v
  have marked : g.stage.hard.get q.source=true :=
    HardeningPipeline.source_hard (prepared q params) (positive q)
      params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard
  have original := (owners q.source).mpr marked
  have start := NativeDemandPrices.source_clock C dist metric calibration layout.sourceSeed layout.sourceCover layout.sourceForce
  have supply := NativeDemandPrices.supplies C dist deadlines metric (positive q) owners original start steps
  have facts := NativeDemandInduction.cover_of_supply C dist metric (positive q) owners original
    (fun v => NativeDemandPrices.erase_supply C dist deadlines (supply v))
  have exact := (NativeLastWrites.answer_exact C facts).1
  apply NativeQuotient.finish_checked q (fun v => decide (v=q.source))
  intro v
  refine ⟨dist v,?_,metric v⟩
  have read : ((Vector.ofFn C.answer).get v)=C.answer v := Vector.getElem_ofFn v.isLt
  change (Vector.ofFn C.answer).get v=some (dist v)
  rw [read]
  exact (exact v (dist v)).mpr (metric v)

abbrev Quotient (es : InputEdges n m ℝ≥0) (s : Fin n) := (sourceMask es s).Quotient

/-- The compiler receives the actual source quotient and its geometry,
without access to a shortest-distance vector. -/
def solve (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters)
    (compiler : (q : Quotient es s) → Context (geometry q params)) : OutputChecker.Arrays n m ℝ≥0 :=
  finish (compiler (sourceMask es s).quotient)

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters)
    (compiler : (q : Quotient es s) → Context (geometry q params))
    (sound : ∀ q, Layout (compiler q)) :
    OutputChecker.check (solve es s params compiler) s = true :=
  checked _ (sound _)

end UndirectedSSSP.NativeGroupedSolve
