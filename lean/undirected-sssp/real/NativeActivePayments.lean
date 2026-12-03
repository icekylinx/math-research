import NativeHighRoute
import NativePassivePayments

/-! The active proof deadline includes the selected backwards
memory. The actual ready offer still uses its original physical
sentinel phase and pays the barrier from the real current observer. -/

noncomputable section

namespace UndirectedSSSP.NativeActivePayments

open scoped NNReal
open NativeRoles (Address)
open NativeSelectedPaths (Context graph)
open NativeExteriorWriters (cache input)
open NativeReadyActivation (J Served ReadySend)
open NativeActivePropagation (ClockPlacement)
open NativeBodyPaths (BodySite)
open NativeSoftBudgets (data sentinelLimit)
open NativePassivePayments (r)
open ProxyCalendar.ObservedForest (Nonnegative barrier)
open OriginalOutput (Incident)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount}

abbrev activeEnvelope (g : HardeningPipeline.Geometry es p) (x : Fin n) : ℝ :=
  (data g x).envelope.b.eval

def limit (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (bottom : Fin n → ℝ) (x : Fin n) : ℝ :=
  PhysicalPrices.active (dist x) (r g x) (activeEnvelope g x) (bottom x)

theorem sentinel_le (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (bottom : Fin n → ℝ) (x : Fin n) :
    sentinelLimit g dist x ≤ limit g dist bottom x := by
  have radius : r g x = ((data g x).radius : ℝ) := by
    change r g x = (((cache g).get x).radius : ℝ)
    rw [NativeRoles.table_read]
  unfold limit PhysicalPrices.active
  change (dist x : ℝ) + (((data g x).radius : ℝ) - activeEnvelope g x) ≤ _
  rw [← radius]
  linarith [PhysicalPrices.debt_nonneg (bottom x) (r g x)]

private theorem envelope_pair (g : HardeningPipeline.Geometry es p) {x y : Fin n} {j : Fin g.bodyCount}
    (fromSite : BodySite g j x) (toSite : BodySite g j y) :
    PhysicalPrices.EnvelopePair (r g x) (r g y) (activeEnvelope g x) (activeEnvelope g y) := by
  have atX := fromSite.2
  have atY := toSite.2
  rw [NativeRoles.table_read] at atX atY
  constructor
  · intro order
    have known := (NativeShellBudgets.body_envelopes_mono_lipschitz g x y j atX atY (by exact_mod_cast order)).2
    exact ⟨known.1,by linarith [known.2]⟩
  · intro order
    have known := (NativeShellBudgets.body_envelopes_mono_lipschitz g y x j atY atX (by exact_mod_cast order)).2
    exact ⟨known.1,by linarith [known.2]⟩

private theorem source_limit (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (bottom : Fin n → ℝ)
    {x y : Fin n} (band : bottom x = bottom y ∨ bottom x ≤ r g x) :
    limit g dist bottom x ≤ PhysicalPrices.active (dist x) (r g x) (activeEnvelope g x) (bottom y) := by
  unfold limit
  rcases band with same | native
  · rw [same]
  · unfold PhysicalPrices.active
    rw [PhysicalPrices.native_debt native]
    linarith [PhysicalPrices.debt_nonneg (bottom y) (r g x)]

/-- The static obstacle of an active leg uses the body envelope at
the true radii, with the remembered bottom selected backwards. -/
inductive Charge (g : HardeningPipeline.Geometry es p) (bottom : Fin n → ℝ) (x y : Fin n)
    (w : ℝ≥0) (gap : ℝ) : Prop
  | regular (memory : bottom x = bottom y ∨ bottom x ≤ r g x)
      (paid : gap ≤ 0 ∨ (r g x ≤ r g y ∧ gap ≤ 7*(w : ℝ)/8))
  | shortReset (sourceNative : bottom x ≤ r g x) (drop : 2*r g x ≤ bottom y)
      (paid : gap ≤ bottom y/16)
  | longReset (sourceNative : bottom x ≤ r g x) (long : 4 * max (r g x) (r g y) < (w : ℝ))
      (paid : gap ≤ max (((w : ℝ) + r g x + r g y) / 786432)
        (max (2*r g x/65536) (2*r g y/65536)))

theorem step_paid {x y : Fin n} {i : Fin m} {w : ℝ≥0} (edge : Incident (graph es) i x w y)
    (tight : dist x + w = dist y) (tail : BodySite g j x) (head : BodySite g j y)
    (bottom : Fin n → ℝ) {gap : ℝ} (charge : Charge g bottom x y w gap) :
    limit g dist bottom x + gap ≤ limit g dist bottom y := by
  have lip : r g y ≤ r g x+(w : ℝ) := by exact_mod_cast NativeShortestDependencies.radius_le_of_edge g edge.reverse
  have back : r g x ≤ r g y+(w : ℝ) := by exact_mod_cast NativeShortestDependencies.radius_le_of_edge g edge
  have distance : (dist x : ℝ)+(w : ℝ) = (dist y : ℝ) := by exact_mod_cast tight
  have pair := envelope_pair g tail head
  have positive := w.coe_nonneg
  cases charge with
  | regular memory paid =>
    have source := source_limit g dist bottom memory
    have gain := PhysicalPrices.active_same (d := (dist x : ℝ)) (m := bottom y) pair lip back
    unfold limit at source
    unfold limit
    rw [← distance]
    rcases paid with ordered | ⟨rise,paid⟩
    · linarith [gain.1]
    · linarith [gain.2 rise]
  | shortReset sourceNative drop paid =>
    have gain := PhysicalPrices.active_reset (d := (dist x : ℝ)) pair lip back sourceNative drop
    unfold limit
    rw [← distance]
    linarith
  | longReset sourceNative long paid =>
    have lenX := le_max_left (r g x) (r g y)
    have lenY := le_max_right (r g x) (r g y)
    have small : gap ≤ (w : ℝ)/2 :=
      paid.trans (max_le (by linarith) (max_le (by linarith) (by linarith)))
    unfold limit PhysicalPrices.active
    rw [← distance,PhysicalPrices.native_debt sourceNative]
    have debt := PhysicalPrices.debt_nonneg (bottom y) (r g y)
    rcases le_total (r g x) (r g y) with increase | decrease
    · have linear := (pair.1 increase).2
      linarith
    · have monotone := (pair.2 decrease).1
      linarith [(NativeShortestDependencies.radius g x).coe_nonneg,(NativeShortestDependencies.radius g y).coe_nonneg]

/-- A ready observer may serve a different previous site in its
container. Its already-certified proof deadline suffices for the
actual addressed receiver and its real archived source cut. -/
theorem shared_clock (C : Context g) (bottom : Fin n → ℝ) {x y : Fin n}
    (current : Served C dist (limit g dist bottom) x) (send : ReadySend C dist x (J y))
    (tail : BodySite g j x) (head : BodySite g j y)
    (same : C.placed.root (J y) = C.placed.root (J current.observer))
    (nonnegative : Nonnegative current.event.rootRun.job.tree)
    (different : J current.observer ≠ J y)
    (allocated : ∀ site, current.event.rootRun.job.location.handle site = some (J y) →
      current.event.rootRun.job.location.address (J y) = site)
    (paid : Charge g bottom x y ((input es).get send.id).weight
      (barrier current.event.sample.reading.address (current.event.rootRun.job.location.address (J y)))) :
    ClockPlacement C current.event (J y) (limit g dist bottom y) := by
  have exactTail : send.item.batch.ticket.site = x := congrArg Address.site send.donor
  have edge := Eq.mp (congrArg (fun a => Incident (graph es) send.id a ((input es).get send.id).weight y) exactTail)
    send.edge
  have gap := step_paid edge send.tight tail head bottom paid
  exact .shared same nonnegative different allocated ((add_le_add current.key le_rfl).trans gap)

/-- If the actual observer is already the requested J, its own
baseline admits that receipt. Otherwise inspect the actual bank and
pay the same-container catch-up if it is still live. -/
theorem same_container (C : Context g) (bottom : Fin n → ℝ) {x y : Fin n}
    (metric : NativeSoftDemand.Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (current : Served C dist (limit g dist bottom) x) (send : ReadySend C dist x (J y))
    (program : NativePassiveReceipts.Program C.rows s) (paid : NativeSoftDemand.Paid program)
    (selected : RawRetirement.Protected program.seed program.leg (NativeReadyActivation.receipt y))
    (due : NativeSoftDemand.RawDeadline C metric program (J y) (NativeReadyActivation.receipt y))
    (home : current.event.rootRun.job.location.ports.ticketRoot (NativeReadyActivation.receipt y) ≤ current.event.rootRun.job.id)
    (scope : NativeReadyActivation.SameContainer C current.observer y)
    (advance : limit g dist bottom x ≤ limit g dist bottom y)
    (nonnegative : Nonnegative current.event.rootRun.job.tree)
    (allocated : ∀ site, current.event.rootRun.job.location.handle site = some (J y) →
      current.event.rootRun.job.location.address (J y) = site)
    (amount : NativeSoftBudgets.EnvelopeCaps g y)
    (moves : let loc := current.event.rootRun.job.location
      barrier (loc.address (loc.ports.ticket (NativeReadyActivation.receipt y))) current.event.sample.reading.address +
        barrier current.event.sample.reading.address (loc.address (J y)) ≤ 4*((data g y).radius : ℝ)/65536)
    (dispatch : NativeSoftDemand.ReadyDispatch send current)
    (cover : NativeSelectedPaths.CoversSite C (J y)) :
    NativeReadyActivation.Advancement (metric := metric) program send current := by
  by_cases atHead : current.observer = y
  · obtain ⟨observer,event,served,key,raw⟩ := current
    change observer = y at atHead
    subst observer
    have exactPrice := NativeActivePropagation.read_paid_ticket C event dist metric calibration program paid
      (NativeReadyActivation.receipt y) selected (due event)
    exact .reuse ⟨rfl,rfl,rfl⟩ (key.trans advance) ⟨dist y,exactPrice⟩
  · have movement := (NativeSoftBudgets.container_catchup C metric program current amount moves).trans
      (sentinel_le g dist bottom y)
    have scalar : send.price ≤ limit g dist bottom y := send.price_at_head.trans_le (sentinel_le g dist bottom y)
    exact NativeHighCatchup.same_container_step C current program paid selected home scope atHead advance nonnegative
      allocated movement send dispatch.matching dispatch.handles scalar cover due

end UndirectedSSSP.NativeActivePayments
