import NativeBaseLowHosts
import NativeBaseLastEntry

/-! A low site with an interior canonical parent always has an actual
positive body suffix. The final exterior writer and the independent
hard host both lie strictly earlier in protected height. They provide
the raw clone and clock separately at the very same observed H. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeBaseLowSuffix
open scoped NNReal
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedBoundary (cache edges label)
open NativeBaseReentries (Timed rad PaysAt)
open NativeBaseLowHosts (Clocked Prior height low cap)
open NativeBaseLastEntry (Crossing)
open NativeBasePassive (Fits slot)
open NativeBaseTiming (layout)
open NativeBaseSoftClocks (host late)
open NativeStationRows (Flavor)
open OriginalOutput (Incident)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {p : Parameters} {ε : ℝ} {ep : 0 < ε}

private theorem source_free (q : mask.Quotient) (p : Parameters) : (geometry q p).owner.get q.source = none := by
  apply (NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
    p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard p.envelopeDenominator p.floor q.source).mpr
  exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
    p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard

private def extend {N M K : Nat} {z : Fin N} {input : OriginalMarks.Original N M} {prep : OriginalMarks.Prepared input z K}
    (g : HardeningPipeline.Geometry input prep) (dist : Fin N → ℝ≥0) {j : Fin g.bodyCount} {u v : Fin N}
    (c : NativeShortestDependencies.Crossing g dist j u) {i : Fin M} {w : ℝ≥0}
    (edge : Incident (NativeSelectedPaths.graph input) i u w v) (positive : 0 < w) (tight : dist u + w = dist v)
    (fromBody : g.owner.get u = some j) (toBody : g.owner.get v = some j) :
    {crossing : NativeShortestDependencies.Crossing g dist j v // 0 < crossing.rest} := by
  refine ⟨⟨c.tail,c.head,c.id,c.weight,c.rest + w,c.outside,c.inside,c.edge,c.pathToTail,c.first,
    c.suffix.snoc edge ⟨fromBody,toBody⟩,?_,c.earlier.trans (NativeShortestDependencies.edge_height_lt g dist edge positive tight)⟩,
    add_pos_of_nonneg_of_pos zero_le positive⟩
  rw [←add_assoc,c.length,tight]

/-- Extending the actual chosen shortest path to the canonical parent
by its original edge forces a positive final suffix, even when another
shortest path at the same vertex enters directly. -/
def last (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) (away : v ≠ q.source)
    (j : Fin (geometry q p).bodyCount) (owned : (geometry q p).owner.get v = some j)
    (same : (geometry q p).owner.get (NativeCopiedBoundary.parent q v away).tail = some j) :
    {c : Crossing q p j v // 0 < c.rest} := by
  let e := NativeCopiedBoundary.parent q v away
  let c : Crossing q p j e.tail := (NativeShortestDependencies.last_crossing (geometry q p) (label q) (NativeCopiedBoundary.metric q)
    (NativeGroupedSolve.positive q) (source_free q p) (v := e.tail) (body := j) same).some
  have positive : 0 < ((edges q).get e.id).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q e.id
  exact extend (geometry q p) (label q) c e.edge positive e.tight same owned

/-- A low interior endpoint has two real predecessors: the terminal's
last exterior writer and its hard host. The checked time and stored
clone below belong to the same physical callback. -/
theorem station (guard : 1 ≤ p.guard) (small : ε ≤ 1/32) {j : Fin (geometry q p).bodyCount} {v : Fin q.addresses.size}
    (owned : (geometry q p).owner.get v = some j) (classified : low q p v = true)
    (c : Crossing q p j v) (positive : 0 < c.rest) (prior : Prior q p ε ep v)
    (paid : NativeBaseLastEntry.Pays q p ε (cap q p c.tail) c.tail c.weight c.head)
    (inside : ∀ {x w y}, NativeBodyPaths.Leg (geometry q p) j x w y → Fits q p ε (slot x) w (slot y))
    (amount : NativeSoftBudgets.EnvelopeCaps (geometry q p) v) : Nonempty (Clocked q p ε ep v) := by
  have soft := (NativeBaseLastEntry.body (q := q) (p := p) owned).1
  have earlier : height q p c.tail < height q p v := c.earlier
  obtain ⟨sender⟩ := prior c.tail earlier
  obtain ⟨firm⟩ := NativeBaseLowHosts.prior_host (q := q) (p := p) (ep := ep) (v := v) prior soft classified
  obtain ⟨y⟩ := NativeBasePropagation.observed q p ε ep (late v) (NativeBaseSoftClocks.late_real soft)
  have raw := NativeBaseLastEntry.terminal (q := q) (p := p) (ep := ep) guard c positive sender.toTimed.toStation (cap q p c.tail)
    sender.upper paid inside amount y
  have woke := NativeBaseLowHosts.by_host (q := q) (p := p) (ep := ep) guard small soft classified amount firm y
  have time : y.record.1.key ≤ cap q p v := by simpa only [cap,soft,Bool.false_eq_true,ite_false,classified,ite_true] using woke
  exact ⟨⟨⟨⟨.terminalH,soft,y,raw⟩,time.trans (NativeBaseLowHosts.cap_le_limit q p v)⟩,time⟩⟩

abbrev Shares (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) (away : v ≠ q.source) :=
  ∃ j : Fin (geometry q p).bodyCount, (geometry q p).owner.get v = some j ∧
    (geometry q p).owner.get (NativeCopiedBoundary.parent q v away).tail = some j ∧ low q p v = true

/-- Finite parent-height induction uses passive suffixes at every low
site whose actual numbered parent lies in the same body. Only the
remaining parents use a direct paid active step. -/
theorem reached (compare : DecidableLE ℝ) (guard : 1 ≤ p.guard) (small : ε ≤ 1/32)
    (caps : ∀ v, ((cache q p).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) v)
    (direct : ∀ v (away : v ≠ q.source), ¬ Shares q p v away → let e := NativeCopiedBoundary.parent q v away
      PaysAt q p ε (cap q p e.tail) e.tail ((edges q).get e.id).weight v)
    (entrances : ∀ v (away : v ≠ q.source) j (owned : (geometry q p).owner.get v = some j)
      (same : (geometry q p).owner.get (NativeCopiedBoundary.parent q v away).tail = some j), low q p v = true →
      let c := (last q p v away j owned same).val
      NativeBaseLastEntry.Pays q p ε (cap q p c.tail) c.tail c.weight c.head)
    (internal : ∀ j {x w y}, NativeBodyPaths.Leg (geometry q p) j x w y → Fits q p ε (slot x) w (slot y))
    (v : Fin q.addresses.size) : Nonempty (Clocked q p ε ep v) := by
  have act (v : Fin q.addresses.size) (prior : Prior q p ε ep v) : Nonempty (Clocked q p ε ep v) := by
    by_cases src : v = q.source
    · subst v
      obtain ⟨raw⟩ := NativeBaseLowHosts.start (q := q) (p := p) (ep := ep) compare
      exact NativeBaseLowHosts.refine_clock (q := q) (p := p) (ep := ep) guard small raw (caps q.source)
        (NativeBaseLowHosts.prior_host (v := q.source) prior)
    by_cases body : Shares q p v src
    · obtain ⟨j,owned,same,high⟩ := body
      let c := last q p v src j owned same
      exact station (q := q) (p := p) (ep := ep) guard small owned high c.val c.property prior (entrances v src j owned same high)
        (fun leg => internal j leg) (caps v (NativeBaseLastEntry.body (q := q) (p := p) owned).1)
    · obtain ⟨st⟩ := NativeBaseLowHosts.parent_step (q := q) (p := p) (ep := ep) compare guard src prior (caps v) (direct v src body)
      exact NativeBaseLowHosts.refine_clock (q := q) (p := p) (ep := ep) guard small st (caps v) (NativeBaseLowHosts.prior_host (q := q) (p := p) (ep := ep) (v := v) prior)
  exact NativeShortestDependencies.demands (geometry q p) (label q) (fun z => Nonempty (Clocked q p ε ep z)) act v

end UndirectedSSSP.NativeBaseLowSuffix
