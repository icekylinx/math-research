import NativeShortestDependencies
import NativeActivePropagation

/-! Global induction for exact native output. At a soft site the local
step is given the actual last entry of a shortest path and its in-body
suffix. Other needed earlier hard stations, including low hosts, are
available from the same induction. -/

noncomputable section

namespace UndirectedSSSP.NativeDemandInduction

open scoped NNReal
open NativeRoles (Address)
open NativeSelectedPaths (Context Seen CoversSite graph hard)
open NativeExteriorWriters (Writer Eligible input cache)
open NativeShortestDependencies (Crossing height)
open OriginalOutput (Incident OriginalWalk IsDistance)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable (C : Context g) (dist : Fin n → ℝ≥0)

abbrev weight (es : OriginalMarks.Original n m) (i : Fin m) := ((input es).get i).weight

structure HardRead (v : Fin n) where
  seen : Seen C (hard v)
  raw : seen.record.2.direct (hard v) = some (dist v)
  retained : C.run.book.physical.direct (hard v) = some (dist v)

structure Outgoing (v : Fin n) where
  head : Fin n
  id : Fin m
  edge : Incident (graph es) id v (weight es id) head
  boundary : NativeRoles.Boundary (cache g) v head
  tight : dist v + weight es id = dist head

def Supply (v : Fin n) : Prop :=
  (g.owner.get v=none → Nonempty (HardRead C dist v)) ∧
  ∀ req : Outgoing (g := g) dist v, ∃ writer : Writer C v (dist v), Eligible writer req.head (weight es req.id)

theorem hard_flag (v : Fin n)
    (owners : ∀ x, g.owner.get x=none ↔ g.stage.hard.get x=true) (h : g.owner.get v=none) :
    ((cache g).get v).hard=true := by
  rw [NativeRoles.table_read]
  exact (owners v).mp h

theorem entry_req {body : Fin g.bodyCount} {v : Fin n} (c : Crossing g dist body v) :
    ∃ req : Outgoing (g := g) dist c.tail, req.head=c.head ∧ req.id=c.id := by
  have originalWeight : weight es c.id=c.weight := by
    obtain ⟨row,stored,eq,_⟩ := c.edge
    have read : (input es).get c.id = row := Option.some.inj stored
    exact (congrArg OriginalOutput.Edge.weight read).trans eq
  have outside : NativeRoles.Boundary (cache g) c.tail c.head := by
    apply NativeRoles.boundary_of_apart (cache g)
    simpa only [NativeRoles.table_read,c.inside] using c.outside
  exact ⟨⟨c.head,c.id,originalWeight.symm ▸ c.edge,outside,
    originalWeight.symm ▸ c.first⟩,rfl,rfl⟩

theorem hard_req {v : Fin n} (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (hardV : ((cache g).get v).hard=true) (different : v≠s) :
    ∃ x : Fin n, ∃ req : Outgoing (g := g) dist x, req.head=v := by
  have walk := (metric v).1
  generalize exactCost : dist v = cost at walk
  cases walk with
  | nil => exact (different rfl).elim
  | @snoc y _ w z i prior e _ =>
    have one : OriginalWalk (graph es) y v z := by
      simpa only [zero_add] using (show OriginalWalk (graph es) y v (0+z) from .snoc .nil e trivial)
    have prefixBest := BodyAssembly.shortest_prefix prior one (exactCost ▸ metric v)
    have prefixEq : w=dist y := le_antisymm (prefixBest.2 _ (metric y).1) ((metric y).2 _ prior)
    have edgeEq : weight es i=z := by
      obtain ⟨row,stored,eq,_⟩ := e
      have read : (input es).get i=row := Option.some.inj stored
      exact (congrArg OriginalOutput.Edge.weight read).trans eq
    exact ⟨y,⟨v,i,edgeEq.symm ▸ e,NativeRoles.boundary_of_hard_right (cache g) hardV,
      by rw [edgeEq,←prefixEq,exactCost]⟩,rfl⟩

/-- Local layout obligations only. The hard step has one genuine
incoming writer. The soft step receives a shortest in-body suffix and
the actual writer of its entry. Both may read earlier certified hard
stations. -/
structure Local (C : Context g) (dist : Fin n → ℝ≥0) where
  hardStep : ∀ {x : Fin n} (req : Outgoing (g := g) dist x), ((cache g).get req.head).hard=true →
    ∀ (writer : Writer C x (dist x)), Eligible writer req.head (weight es req.id) →
    Nonempty (HardRead C dist req.head)
  softStep : ∀ {v : Fin n} {j : Fin g.bodyCount} (_owner : g.owner.get v=some j)
    (request : Outgoing (g := g) dist v) (cross : Crossing g dist j v),
    (∀ q, g.owner.get q=none → height g dist q < height g dist v → Nonempty (HardRead C dist q)) →
    ∀ (writer : Writer C cross.tail (dist cross.tail)), Eligible writer cross.head (weight es cross.id) →
    ∃ result : Writer C v (dist v), Eligible result request.head (weight es request.id)

/-- Clock placement of actual hard stations can be discharged
independently of the soft-body suffix. -/
structure HardPlacement (C : Context g) (dist : Fin n → ℝ≥0) : Prop where
  covers : ∀ y, ((cache g).get y).hard=true → CoversSite C (hard y)
  clock : ∀ {x : Fin n} (req : Outgoing (g := g) dist x), ((cache g).get req.head).hard=true →
    ∀ (writer : Writer C x (dist x)), Eligible writer req.head (weight es req.id) →
    NativeActivePropagation.ClockPlacement C writer.seen (hard req.head) (dist req.head : ℝ)
  separation : ∀ {x : Fin n} (req : Outgoing (g := g) dist x), ((cache g).get req.head).hard=true →
    ∀ (writer : Writer C x (dist x)), Eligible writer req.head (weight es req.id) →
    C.placed.root (hard req.head)=C.placed.root ⟨x,writer.clock⟩ →
      writer.seen.record.1.key + ProxyCalendar.ObservedForest.barrier writer.seen.sample.reading.address
        (writer.seen.rootRun.job.location.address (hard req.head)) < (dist req.head : ℝ)

theorem hardStep_of_placement (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (calibration : NativeSeenPrices.Calibrated C dist metric) (layout : HardPlacement C dist)
    {x : Fin n} (req : Outgoing (g := g) dist x) (hardY : ((cache g).get req.head).hard=true)
    (writer : Writer C x (dist x)) (eligible : Eligible writer req.head (weight es req.id)) :
    Nonempty (HardRead C dist req.head) := by
  have best : IsDistance (graph es) s req.head (dist x+weight es req.id) := req.tight.symm ▸ metric req.head
  obtain ⟨⟨seen,_,raw⟩,saved⟩ := NativeActivePropagation.observe_exterior_hard C writer req.id req.edge
    hardY eligible best dist metric calibration (layout.clock req hardY writer eligible)
    (layout.covers req.head hardY) (layout.separation req hardY writer eligible)
  exact ⟨⟨seen,raw,saved⟩⟩

theorem supplies (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (positive : ∀ i, 0<(es i).cost)
    (owners : ∀ x, g.owner.get x=none ↔ g.stage.hard.get x=true)
    (source : g.owner.get s=none)
    (seed : C.placed.root (hard s) ∈ C.seeds) (covers : CoversSite C (hard s))
    (steps : Local C dist) : ∀ v, Supply C dist v := by
  have positiveWeight (i : Fin m) : 0 < (weight es i) := by
    simp only [weight, input, HardeningPipeline.edges_get]
    exact positive i
  apply NativeShortestDependencies.demands g dist (Supply C dist)
  intro v prior
  have hardReached (unowned : g.owner.get v=none) : Nonempty (HardRead C dist v) := by
    by_cases original : v=s
    · subst v
      obtain ⟨read,saved⟩ := NativeSelectedPaths.source_exact C seed covers
      obtain ⟨seen,raw⟩ := read
      have start : dist s=0 := le_antisymm ((metric s).2 0 .nil) zero_le
      exact ⟨⟨seen,start.symm ▸ raw,start.symm ▸ saved⟩⟩
    · have atHard := hard_flag v owners unowned
      obtain ⟨tail,req,rfl⟩ := hard_req dist metric atHard original
      have below := NativeShortestDependencies.edge_height_lt g dist req.edge (positiveWeight _) req.tight
      obtain ⟨writer,eligible⟩ := (prior tail below).2 req
      exact steps.hardStep req atHard writer eligible
  refine ⟨hardReached,fun req => ?_⟩
  cases h : g.owner.get v with
  | none =>
    obtain ⟨read⟩ := hardReached h
    exact ⟨Writer.direct read.seen read.raw,Writer.hard_eligible read.seen read.raw (hard_flag v owners h)⟩
  | some j =>
    obtain ⟨cross⟩ := NativeShortestDependencies.last_crossing g dist metric positive source h
    obtain ⟨outer,headRel,idRel⟩ := entry_req dist cross
    obtain ⟨writer,eligible⟩ := (prior cross.tail cross.earlier).2 outer
    exact steps.softStep h req cross (fun q oq earlier => (prior q earlier).1 oq) writer
      (by rwa [← headRel,← idRel])

/-- The constructed witnesses are real output writes and exact hard
slots, so the general output checker accepts the native execution. -/
theorem cover_of_supply (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (positive : ∀ i, 0<(es i).cost)
    (owners : ∀ x, g.owner.get x=none ↔ g.stage.hard.get x=true)
    (source : g.owner.get s=none)
    (ready : ∀ v, Supply C dist v) : NativeLastWrites.Cover C := by
  refine ⟨?_,?_⟩
  · intro v d h best
    obtain ⟨read⟩ := (ready v).1 h
    have eq : dist v=d := le_antisymm ((metric v).2 _ best.1) (best.2 _ (metric v).1)
    exact eq ▸ read.retained
  · intro v body d owner best
    obtain ⟨cross⟩ := NativeShortestDependencies.last_crossing g dist metric positive source owner
    obtain ⟨req,headRel,idRel⟩ := entry_req dist cross
    obtain ⟨writer,eligible⟩ := (ready cross.tail).2 req
    have sameWeight : weight es cross.id=cross.weight := by
      obtain ⟨row,stored,eq,_⟩ := cross.edge
      have read : (input es).get cross.id=row := Option.some.inj stored
      exact (congrArg OriginalOutput.Edge.weight read).trans eq
    have different : ((cache g).get cross.head).hard=false := by
      apply Bool.eq_false_of_not_eq_true
      intro hard
      rw [NativeRoles.table_read] at hard
      have none := (owners _).mpr hard
      rw [cross.inside] at none
      contradiction
    have dEq : dist v=d := le_antisymm ((metric v).2 _ best.1) (best.2 _ (metric v).1)
    have actualEdge : Incident (graph es) cross.id cross.tail ((input es).get cross.id).weight cross.head := by
      change Incident (graph es) cross.id cross.tail (weight es cross.id) cross.head
      rw [sameWeight]
      exact cross.edge
    refine ⟨⟨cross.tail,cross.head,cross.id,dist cross.tail,cross.rest,writer,actualEdge,
      ?_,?_,different,cross.inside,cross.suffix,?_⟩⟩
    · simpa only [headRel] using req.boundary
    · simpa only [headRel,idRel] using eligible
    · change dist cross.tail+weight es cross.id+cross.rest=d
      rw [sameWeight,cross.first,cross.length,dEq]

theorem finish_of_supply (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (positive : ∀ i, 0<(es i).cost)
    (owners : ∀ x, g.owner.get x=none ↔ g.stage.hard.get x=true)
    (source : g.owner.get s=none)
    (ready : ∀ v, Supply C dist v) : OutputChecker.check C.finish s = true :=
  NativeLastWrites.finish_checked C (cover_of_supply C dist metric positive owners source ready)

theorem finish_checked (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (positive : ∀ i, 0<(es i).cost)
    (owners : ∀ x, g.owner.get x=none ↔ g.stage.hard.get x=true)
    (source : g.owner.get s=none)
    (seed : C.placed.root (hard s) ∈ C.seeds) (covers : CoversSite C (hard s))
    (steps : Local C dist) : OutputChecker.check C.finish s = true :=
  finish_of_supply C dist metric positive owners source (supplies C dist metric positive owners source seed covers steps)

end UndirectedSSSP.NativeDemandInduction
