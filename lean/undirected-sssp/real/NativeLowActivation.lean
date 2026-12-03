import NativeActivePropagation

/-! The low H clock is woken by the actual hard host. Its clock
deadline and the exact raw clone use their independent physical paths. -/

noncomputable section

namespace UndirectedSSSP.NativeLowActivation

open scoped NNReal
open NativeRoles (Address)
open NativeSelectedPaths (Context Seen CoversSite graph hard)
open NativeExteriorWriters (Writer cache input late)
open NativeActivePropagation (ClockPlacement)
open PhysicalBusiness (Batch Donor)
open OriginalOutput (IsDistance)
open ProxyCalendar.ObservedForest (barrier)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

def wakePrice (g : HardeningPipeline.Geometry es p) (d : ℝ≥0) (v : Fin n) : ℝ :=
  (d : ℝ) + 16 * ((cache g).get v).envelope.beta

/-- The compiled hard-host batch actually sends its wake with the hard
callback's own typed cut, using the hard direct physical price. -/
theorem host_offer (C : Context geometry) {x v : Fin n} (station : Seen C (hard x)) (d : ℝ≥0)
    (direct : station.record.2.direct (hard x) = some d)
    (soft : geometry.stage.hard.get v = false) (host : ((cache geometry).get v).host = x) :
    NativeActivePropagation.offer station (late v) (wakePrice geometry d v) ∈ station.rootRun.after.offers := by
  let data := cache geometry
  let wake : NativeRoles.Wake n := ⟨x,v,(data.get v).envelope.beta⟩
  let b := NativeRoles.Wake.batch (edges := input es) data C.placed wake
  have compiled : wake ∈ NativeRoles.wakes data := by
    simpa only [host] using NativeRoles.wake_registered geometry v soft
  have installed : b ∈ C.rows.batches := by
    change b ∈ _ ++ (NativeRoles.wakes data).map _
    exact List.mem_append_right _ (List.mem_map.mpr ⟨wake,compiled,rfl⟩)
  have fixed := ExteriorWrites.direct_source b station.record.1 station.record.2 d
    (congrArg Donor.direct station.address.symm) direct
  exact NativeActivePropagation.recorded_scalar C station b installed d fixed
    (.hostWake (NativeRoles.fire data C.placed (late v)) wake.beta) (List.mem_singleton_self _) _ rfl

/-- A low H receives its clock from the actual hard host in either an
opened shared root or a later root activated by this independent wake. -/
theorem observe_low (C : Context geometry) {x v : Fin n} (station : Seen C (hard x)) (d : ℝ≥0)
    (direct : station.record.2.direct (hard x) = some d)
    (soft : geometry.stage.hard.get v = false) (host : ((cache geometry).get v).host = x)
    (limit : ℝ) (price : wakePrice geometry d v ≤ limit)
    (placement : ClockPlacement C station (late v) limit)
    (cover : CoversSite C (late v)) :
    ∃ seen : Seen C (late v), seen.record.1.key ≤ limit :=
  NativeActivePropagation.seen_of_offer C station _ limit (host_offer C station d direct soft host) price placement cover

/-- The low inequality and the compiled envelope bound give the
paper's upper key budget on the hard host's scalar. -/
theorem low_budget {x v : Fin n} (dist : Fin n → ℝ≥0) (alpha : ℝ)
    (low : (dist x : ℝ) ≤ dist v + alpha * ((cache geometry).get v).radius)
    (envelope : 16 * ((cache geometry).get v).envelope.beta ≤ alpha * ((cache geometry).get v).radius) :
    wakePrice geometry (dist x) v ≤ dist v + 2 * alpha * ((cache geometry).get v).radius := by
  unfold wakePrice
  nlinarith only [low,envelope]

/-- The wake selects the actual low H, and its independent protected
clone supplies the exact raw price at that real callback. -/
theorem mature_low (C : Context geometry) {x v : Fin n} (station : Seen C (hard x))
    (dist : Fin n → ℝ≥0) (metric : ∀ u, IsDistance (graph es) s u (dist u))
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (direct : station.record.2.direct (hard x) = some (dist x))
    (soft : geometry.stage.hard.get v = false) (host : ((cache geometry).get v).host = x)
    (limit : ℝ) (price : wakePrice geometry (dist x) v ≤ limit)
    (placement : ClockPlacement C station (late v) limit)
    (cover : CoversSite C (late v)) (program : NativePassiveReceipts.Program C.rows s)
    (proved : ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o)
    (selected : RawRetirement.Protected program.seed program.leg ⟨v,.lateClone⟩)
    (due : ∀ seen : Seen C (late v), let loc := seen.rootRun.job.location
      let clone : Address n := ⟨v,.lateClone⟩
      loc.ports.ticketRoot clone < loc.ports.root ∨
        (loc.ports.ticketRoot clone = loc.ports.root ∧
          loc.ports.adjust clone (program.truth clone) + barrier (loc.address (loc.ports.ticket clone))
            seen.sample.reading.address ≤ (NativeRoles.baselines geometry dist metric).baseline (late v).index.val)) :
    ∃ writer : Writer C v (dist v), writer.clock = .late ∧
      writer.source = ⟨.lateClone,.terminal (late v)⟩ ∧ writer.seen.record.1.key ≤ limit := by
  obtain ⟨seen,upper⟩ := observe_low C station (dist x) direct soft host limit price placement cover
  have raw := NativeActivePropagation.read_paid_ticket C seen dist metric calibration program proved
    ⟨v,.lateClone⟩ selected (due seen)
  exact ⟨Writer.terminal seen .lateClone raw,rfl,rfl,upper⟩

end UndirectedSSSP.NativeLowActivation
