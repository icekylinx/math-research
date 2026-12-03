import NativeDemandInduction

/-! Carry the exact hard key and selected outgoing deadline through
the physical-potential induction. -/

noncomputable section

namespace UndirectedSSSP.NativeDemandPrices

open scoped NNReal
open NativeRoles (Address)
open NativeSelectedPaths (Context Seen CoversSite graph hard initial)
open NativeExteriorWriters (Writer Eligible input cache)
open NativeShortestDependencies (Crossing height)
open NativeDemandInduction (HardRead Outgoing weight hard_flag entry_req hard_req)
open OriginalOutput (IsDistance)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}

structure TimedHardRead (C : Context g) (dist : Fin n → ℝ≥0) (v : Fin n)
    extends HardRead C dist v where
  key : seen.record.1.key = (dist v : ℝ)

structure TimedWriter (C : Context g) (dist : Fin n → ℝ≥0) {v : Fin n}
    (request : Outgoing (g := g) dist v) (limit : ℝ) where
  writer : Writer C v (dist v)
  permitted : Eligible writer request.head (weight es request.id)
  key : writer.seen.record.1.key≤limit

abbrev Deadline (dist : Fin n → ℝ≥0) :=
  ∀ {v : Fin n}, Outgoing (g := g) dist v → ℝ

def Supply (C : Context g) (dist : Fin n → ℝ≥0) (deadline : Deadline (g := g) dist) (v : Fin n) : Prop :=
  (g.owner.get v=none → Nonempty (TimedHardRead C dist v)) ∧
  ∀ req : Outgoing (g := g) dist v, Nonempty (TimedWriter C dist req (deadline req))

private theorem offers_le_force (key : Nat) (force : ℝ) (offers : List ProxyCalendar.Offer) :
    ScalarExecution.current key force offers ≤ force := by
  induction offers with
  | nil => exact le_rfl
  | cons item tail ih =>
    rw [ScalarExecution.current]
    split
    · exact (min_le_right _ _).trans ih
    · exact ih

private theorem read_key (C : Context g) {a : Address n} (read : Seen C a) :
    read.record.1.key ≤ read.rootRun.job.force read.rootRun.before a := by
  let r := read.rootRun
  have actual := NativeEntryRelease.executed_result C.rows C.seeds C.jobs (initial (s := s)) r read.opened
  have fired : read.record.1 ∈ (r.job.run C.rows r.before).fires := by
    change read.record.1 ∈ (r.job.run C.rows r.before).result.2.map NativeSchedule.Reading.event
    rw [← actual]
    exact read.firing
  obtain ⟨bottom,ports⟩ := C.ports r.job
    (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) r read.opened).1
  have find (v : Address n) : (r.job.location.ports.template v).address=v.index.val := by
    rw [ports]
    rfl
  have injective : Function.Injective (fun v => (r.job.location.ports.template v).address) := by
    intro u v same
    change (r.job.location.ports.template u).address=(r.job.location.ports.template v).address at same
    rw [find,find] at same
    exact Address.index_injective (Fin.ext same)
  have latest := NativeHostWake.callback_upper C.rows r.job r.before fired a (read.address.trans (find a).symm) injective
  exact latest.trans (offers_le_force _ _ _)

theorem source_clock (C : Context g) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (seed : C.placed.root (hard s) ∈ C.seeds) (cover : CoversSite C (hard s))
    (sourceForce : ∀ job∈C.jobs, ∀ book, job.force book (hard s)≤0) :
    Nonempty (TimedHardRead C dist s) := by
  obtain ⟨⟨seen,raw⟩,saved⟩ := NativeSelectedPaths.source_exact C seed cover
  have start : dist s=0 := le_antisymm ((metric s).2 0 .nil) zero_le
  have floor := NativeSeenPrices.lower C dist metric calibration seen
  have trueFloor : (NativeRoles.baselines g dist metric).baseline (hard s).index.val = (dist s : ℝ) := by
    unfold RoleBaselines.Model.baseline NativeRoles.baselines
    simp only [NativeRoles.Address.decode_index]
    rfl
  rw [trueFloor] at floor
  have belongs := (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) seen.rootRun seen.opened).1
  have top : seen.record.1.key≤(dist s:ℝ) := by
    rw [start,NNReal.coe_zero]
    exact (read_key C seen).trans (sourceForce _ belongs _)
  exact ⟨⟨⟨seen,start.symm ▸ raw,start.symm ▸ saved⟩,le_antisymm top floor⟩⟩

/-- Local obligations use the exact hard keys and the previous writer's
selected outgoing bound. -/
structure Local (C : Context g) (dist : Fin n → ℝ≥0) (deadline : Deadline (g := g) dist) where
  hardLimit : ∀ {v : Fin n} (req : Outgoing (g := g) dist v), ((cache g).get v).hard=true →
    (dist v:ℝ)≤deadline req
  hardStep : ∀ {v : Fin n} (req : Outgoing (g := g) dist v), ((cache g).get req.head).hard=true →
    TimedWriter C dist req (deadline req) → Nonempty (TimedHardRead C dist req.head)
  softStep : ∀ {v : Fin n} {body : Fin g.bodyCount} (req : Outgoing (g := g) dist v)
    (cross : Crossing g dist body v) (incoming : Outgoing (g := g) dist cross.tail),
    incoming.head=cross.head → incoming.id=cross.id →
    (∀ q, g.owner.get q=none → height g dist q < height g dist v → Nonempty (TimedHardRead C dist q)) →
    TimedWriter C dist incoming (deadline incoming) → Nonempty (TimedWriter C dist req (deadline req))

theorem hardStep_of_placement (C : Context g) (dist : Fin n → ℝ≥0)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    {x : Fin n} (req : Outgoing (g := g) dist x)
    (hardY : ((cache g).get req.head).hard=true)
    {limit : ℝ} (sent : TimedWriter C dist req limit)
    (placement : NativeActivePropagation.ClockPlacement C sent.writer.seen (hard req.head) (dist req.head : ℝ))
    (cover : CoversSite C (hard req.head))
    (separate : C.placed.root (hard req.head)=C.placed.root ⟨x,sent.writer.clock⟩ →
      sent.writer.seen.record.1.key + ProxyCalendar.ObservedForest.barrier sent.writer.seen.sample.reading.address
        (sent.writer.seen.rootRun.job.location.address (hard req.head)) < (dist req.head : ℝ)) :
    Nonempty (TimedHardRead C dist req.head) := by
  have tight : IsDistance (graph es) s req.head (dist x+weight es req.id) := req.tight.symm ▸ metric req.head
  obtain ⟨⟨seen,key,raw⟩,saved⟩ := NativeActivePropagation.observe_exterior_hard C sent.writer req.id req.edge
    hardY sent.permitted tight dist metric calibration placement cover separate
  exact ⟨⟨⟨seen,raw,saved⟩,key⟩⟩

theorem supplies (C : Context g) (dist : Fin n → ℝ≥0) (deadline : Deadline (g := g) dist)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (positive : ∀ i, 0<(es i).cost)
    (owners : ∀ v, g.owner.get v=none ↔ g.stage.hard.get v=true)
    (source : g.owner.get s=none) (start : Nonempty (TimedHardRead C dist s))
    (steps : Local C dist deadline) : ∀ v, Supply C dist deadline v := by
  apply NativeShortestDependencies.demands g dist (Supply C dist deadline)
  intro v prior
  have hardReached (unowned : g.owner.get v=none) : Nonempty (TimedHardRead C dist v) := by
    by_cases original : v=s
    · exact original.symm ▸ start
    · have marked := hard_flag v owners unowned
      obtain ⟨tail,req,rfl⟩ := hard_req dist metric marked original
      have weightPositive : 0<weight es req.id := by
        simpa only [weight,input,HardeningPipeline.edges_get] using positive req.id
      have earlier := NativeShortestDependencies.edge_height_lt g dist req.edge weightPositive req.tight
      obtain ⟨writer⟩ := (prior tail earlier).2 req
      exact steps.hardStep req marked writer
  refine ⟨hardReached,fun req => ?_⟩
  cases owner : g.owner.get v with
  | none =>
    obtain ⟨known⟩ := hardReached owner
    have marked := hard_flag v owners owner
    exact ⟨⟨Writer.direct known.seen known.raw,Writer.hard_eligible known.seen known.raw marked,
      known.key.le.trans (steps.hardLimit req marked)⟩⟩
  | some body =>
    obtain ⟨cross⟩ := NativeShortestDependencies.last_crossing g dist metric positive source owner
    obtain ⟨incoming,head,id⟩ := entry_req dist cross
    obtain ⟨sent⟩ := (prior cross.tail cross.earlier).2 incoming
    exact steps.softStep req cross incoming head id (fun q oq h => (prior q h).1 oq) sent

theorem erase_supply (C : Context g) (dist : Fin n → ℝ≥0) (deadline : Deadline (g := g) dist)
    {v : Fin n} (rated : Supply C dist deadline v) : NativeDemandInduction.Supply C dist v := by
  constructor
  · intro marked
    obtain ⟨known⟩ := rated.1 marked
    exact ⟨known.toHardRead⟩
  · intro req
    obtain ⟨sent⟩ := rated.2 req
    exact ⟨sent.writer,sent.permitted⟩

theorem finish_checked (C : Context g) (dist : Fin n → ℝ≥0) (deadline : Deadline (g := g) dist)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (positive : ∀ i, 0<(es i).cost)
    (owners : ∀ v, g.owner.get v=none ↔ g.stage.hard.get v=true)
    (source : g.owner.get s=none) (start : Nonempty (TimedHardRead C dist s))
    (steps : Local C dist deadline) : OutputChecker.check C.finish s = true := by
  have rated := supplies C dist deadline metric positive owners source start steps
  exact NativeDemandInduction.finish_of_supply C dist metric positive owners source
    (fun v => erase_supply C dist deadline (rated v))

end UndirectedSSSP.NativeDemandPrices
