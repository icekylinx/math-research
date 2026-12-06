import NativeSoftBudgets
import NativeExteriorPrices

/-! Convert a certified outgoing deadline and the physical crossing
case into the typed exterior I release. The classification uses the
same true low or high bound carried by the global induction. -/

noncomputable section

namespace UndirectedSSSP.NativeCrossingPayments

open scoped NNReal
open NativeRoles (Address Role)
open NativeSelectedPaths (Context entry initial)
open NativeExteriorWriters (cache Writer)
open NativeDemandPrices (TimedWriter)
open NativeDemandInduction (Outgoing weight)
open NativeSoftDemand (terminalRole useEarly)
open NativeSoftBudgets (data classifier deadline deadline_high deadline_low deadline_hard lowLimit EnvelopeCaps)
open ProxyCalendar.ObservedForest (barrier)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {dist : Fin n → ℝ≥0} {x : Fin n}

abbrev rad (g : HardeningPipeline.Geometry es p) (v : Fin n) : ℝ := (data g v).radius
abbrev beta (g : HardeningPipeline.Geometry es p) (v : Fin n) : ℝ := (data g v).envelope.beta
abbrev grant (g : HardeningPipeline.Geometry es p) (v : Fin n) : ℝ := (data g v).budget

private theorem radius_actual (g : HardeningPipeline.Geometry es p) (v : Fin n) :
    rad g v = (NativeShortestDependencies.radius g v : ℝ) := by
  change (((cache g).get v).radius : ℝ) = (NativeShortestDependencies.radius g v : ℝ)
  rw [NativeRoles.table_read]

private theorem deadline_early (C : Context g) (req : Outgoing (g := g) dist x)
    (soft : (data g x).hard = false) (high : (classifier g dist).low x = false)
    (early : useEarly C (classifier g dist) req = true) :
    deadline C dist req = (dist x : ℝ) + rad g x - 8 * beta g x := by
  rw [deadline_high C dist req soft high]
  simp only [terminalRole,early,ite_true]
  change (dist x : ℝ) + (rad g x-8*beta g x) = _
  ring

private theorem deadline_late (C : Context g) (req : Outgoing (g := g) dist x)
    (soft : (data g x).hard = false) (high : (classifier g dist).low x = false)
    (late : useEarly C (classifier g dist) req = false) :
    deadline C dist req = (dist x : ℝ) + rad g x + 16 * beta g x := by
  rw [deadline_high C dist req soft high]
  simp only [terminalRole,late,Bool.false_eq_true,ite_false]
  change (dist x : ℝ) + (rad g x+16*beta g x) = _
  ring

theorem deadline_double (C : Context g) (req : Outgoing (g := g) dist x)
    (small : (data g x).hard = false → EnvelopeCaps g x) :
    deadline C dist req ≤ (dist x : ℝ) + 2 * rad g x := by
  have radius := (data g x).radius.coe_nonneg
  cases soft : (data g x).hard with
  | false =>
    have amount := small soft
    cases kind : (classifier g dist).low x with
    | false =>
      cases early : useEarly C (classifier g dist) req with
      | false =>
        rw [deadline_late C req soft kind early]
        linarith [amount.beta]
      | true =>
        rw [deadline_early C req soft kind early]
        linarith [NativeDelays.cached_beta_nonneg g x]
    | true =>
      rw [deadline_low C dist req soft kind]
      unfold lowLimit
      linarith
  | true =>
    rw [deadline_hard C dist req soft]
    linarith

/-- The crossing table states each already-calculated physical L/R
and endpoint cost before the passive head receives its raw price. -/
inductive CrossingCharge (C : Context g) (req : Outgoing (g := g) dist x) (gap : ℝ) : Prop
  | hardSum (hard : (data g x).hard = true) (pay : gap ≤ (weight es req.id : ℝ) - rad g req.head)
  | highSum (soft : (data g x).hard = false) (high : (classifier g dist).low x = false)
      (early : useEarly C (classifier g dist) req = true)
      (pay : gap ≤ (weight es req.id : ℝ) - rad g x - rad g req.head + beta g x)
  | lowSum (soft : (data g x).hard = false) (low : (classifier g dist).low x = true)
      (pay : gap ≤ (weight es req.id : ℝ) - rad g x - rad g req.head + rad g x/2)
  | strong (sum : 4*(rad g x+rad g req.head) ≤ (weight es req.id : ℝ))
      (small : (data g x).hard = false → EnvelopeCaps g x)
      (pay : gap ≤ (weight es req.id : ℝ)/4)
  | earlyDescent (soft : (data g x).hard = false) (high : (classifier g dist).low x = false)
      (early : useEarly C (classifier g dist) req = true) (budget : 64*rad g req.head ≤ beta g x)
      (pay : gap ≤ beta g x)
  | lowDescent (soft : (data g x).hard = false) (low : (classifier g dist).low x = true)
      (separated : 4*rad g req.head ≤ rad g x) (pay : gap ≤ rad g x/4)
  | ascent (enough : 64*rad g x ≤ grant g req.head)
      (small : (data g x).hard = false → EnvelopeCaps g x)
      (pay : gap ≤ grant g req.head/16)

theorem margin (C : Context g) (req : Outgoing (g := g) dist x)
    (sent : TimedWriter C dist req (deadline C dist req)) {gap : ℝ} (charge : CrossingCharge C req gap) :
    sent.writer.seen.record.1.key + gap ≤ (dist req.head : ℝ) - rad g req.head + grant g req.head/8 := by
  have tight : (dist x : ℝ) + (weight es req.id : ℝ) = (dist req.head : ℝ) := by exact_mod_cast req.tight
  have budgetPositive := (data g req.head).budget.coe_nonneg
  have toTarget : (dist x : ℝ) + (weight es req.id : ℝ) - rad g req.head ≤
      (dist req.head : ℝ) - rad g req.head + grant g req.head/8 := by linarith
  have xRadius := (data g x).radius.coe_nonneg
  have yRadius := (data g req.head).radius.coe_nonneg
  have xBeta := NativeDelays.cached_beta_nonneg g x
  have weightPositive := (weight es req.id).coe_nonneg
  have radiusLeft : rad g x ≤ rad g req.head + (weight es req.id : ℝ) := by
    rw [radius_actual,radius_actual]
    have bound := NativeShortestDependencies.radius_le_of_edge g req.edge
    exact_mod_cast bound
  have radiusRight : rad g req.head ≤ rad g x + (weight es req.id : ℝ) := by
    rw [radius_actual,radius_actual]
    have bound := NativeShortestDependencies.radius_le_of_edge g req.edge.reverse
    exact_mod_cast bound
  have exactLow (soft : (data g x).hard = false) (low : (classifier g dist).low x = true) :
      sent.writer.seen.record.1.key ≤ (dist x : ℝ) + rad g x/32 := by
    have limited := sent.key.trans (le_of_eq (deadline_low C dist req soft low))
    unfold lowLimit at limited
    linarith
  cases charge with
  | hardSum hard pay =>
    have limited := sent.key.trans (le_of_eq (deadline_hard C dist req hard))
    exact (NativeExteriorPrices.hard_sum limited pay).trans toTarget
  | highSum soft high early pay =>
    have limited := sent.key.trans (le_of_eq (deadline_early C req soft high early))
    exact (NativeExteriorPrices.early_sum xBeta limited pay).trans toTarget
  | lowSum soft low pay =>
    exact (NativeExteriorPrices.low_sum (exactLow soft low) pay xRadius).trans toTarget
  | strong radii caps pay =>
    exact (NativeExteriorPrices.strong radii yRadius weightPositive (sent.key.trans (deadline_double C req caps)) pay).trans toTarget
  | earlyDescent soft high early enough pay =>
    have limited := sent.key.trans (le_of_eq (deadline_early C req soft high early))
    exact (NativeExteriorPrices.early_descent radiusLeft enough xBeta limited pay).trans toTarget
  | lowDescent soft low separated pay =>
    exact (NativeExteriorPrices.low_descent radiusLeft separated xRadius (exactLow soft low) pay).trans toTarget
  | ascent enough caps pay =>
    rw [← tight]
    exact NativeExteriorPrices.ascent radiusRight enough budgetPositive (sent.key.trans (deadline_double C req caps)) pay

/-- The surrounding physical job need only supply native passive
memory and the applicable local L/R movement budget. -/
theorem same_root_release (C : Context g) (req : Outgoing (g := g) dist x)
    (sent : TimedWriter C dist req (deadline C dist req))
    (home : C.placed.root ⟨x,sent.writer.clock⟩ = C.placed.root (entry req.head))
    (different : let loc := sent.writer.seen.rootRun.job.location
      sent.writer.seen.sample.reading.address ≠ loc.address (loc.ports.ticket (entry req.head)))
    (grantPositive : 0 < (data g req.head).budget)
    (fits : grant g req.head ≤ (data g req.head).envelope.a.eval)
    (native : ∀ bottom, sent.writer.seen.rootRun.job.location.ports =
      NativeRoles.ports g C.placed sent.writer.seen.rootRun.job.id bottom → bottom (entry req.head) ≤ rad g req.head)
    (charge : let loc := sent.writer.seen.rootRun.job.location
      CrossingCharge C req (barrier sent.writer.seen.sample.reading.address (loc.address (loc.ports.ticket (entry req.head))))) :
    NativeEntryRelease.EntryPlacement C sent.writer.seen req.head (dist req.head) := by
  let see := sent.writer.seen
  have belongs := (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) see.rootRun see.opened).1
  obtain ⟨bottom,ports⟩ := C.ports see.rootRun.job belongs
  exact NativeExteriorPrices.same_root_entry C sent.writer (dist req.head) home different bottom ports
    (native bottom ports) grantPositive fits (margin C req sent charge)

/-- Both high front roles have a strict direct-value margin after
the prescribed receiver movement. -/
theorem strict_front (metric : NativeSoftDemand.Metric (s := s) (es := es) dist) {v : Fin n} {role : Role}
    (front : role = .sentinel ∨ role = .early) (high : (classifier g dist).low v = false)
    (amount : EnvelopeCaps g v) (afford : grant g v ≤ (data g v).envelope.a.eval)
    {key gap : ℝ} (paid : key+gap ≤ (dist v : ℝ)-rad g v+grant g v/8+rad g v/65536) :
    key+gap < (NativeRoles.baselines g dist metric).baseline (Address.index ⟨v,role⟩).val := by
  have before := (NativeSoftBudgets.high_iff g dist v).mp high
  rw [← radius_actual g v] at before
  rcases front with rfl | rfl
  · simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
    change key+gap < (dist (NativeSoftDemand.Host g v) : ℝ) - (data g v).envelope.b.eval
    linarith [amount.active,amount.beta,amount.passive,(data g v).radius.coe_nonneg]
  · simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
    change key+gap < (dist (NativeSoftDemand.Host g v) : ℝ) - 16*beta g v
    linarith [amount.beta,amount.passive,(data g v).radius.coe_nonneg]

/-- A late receiver accepts the external direct write strictly before
its H clock. Here the actual hard arm gives the required lower
baseline even when H is low. -/
theorem strict_late (metric : NativeSoftDemand.Metric (s := s) (es := es) dist) {v : Fin n}
    (owned : 0 < (data g v).budget) (afford : grant g v ≤ (data g v).envelope.a.eval)
    (envelope : (data g v).envelope.a.eval ≤ beta g v)
    {key gap : ℝ} (paid : key+gap ≤ (dist v : ℝ)-rad g v+grant g v/8) :
    key+gap < (NativeRoles.baselines g dist metric).baseline (NativeExteriorWriters.late v).index.val := by
  have link := (NativeRoles.host_sound g v).2
  have triangle := (metric v).2 _ ((metric (NativeSoftDemand.Host g v)).1.append link)
  have arm : (dist v : ℝ) ≤ (dist (NativeSoftDemand.Host g v) : ℝ)+rad g v := by exact_mod_cast triangle
  have grantPositive : 0 < grant g v := by exact_mod_cast owned
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  change key+gap < (dist (NativeSoftDemand.Host g v) : ℝ) + 16*beta g v
  linarith

private theorem active_phase (metric : NativeSoftDemand.Metric (s := s) (es := es) dist) (v : Fin n) {role : Role}
    (active : NativeActivePropagation.ActiveHead role) :
    (NativeRoles.baselines g dist metric).phase (Address.index ⟨v,role⟩).val =
      NativeRoles.phase (cache g) ⟨v,role⟩ := by
  rcases active with rfl | rfl | rfl <;>
    simp only [RoleBaselines.Model.phase,NativeRoles.baselines,NativeRoles.Address.decode_index] <;> rfl

/-- A strict direct-bank order already pays the clock at the real
ordinary candidate. Both proofs use the same typed receiver slot. -/
def direct_layout (C : Context g) (metric : NativeSoftDemand.Metric (s := s) (es := es) dist)
    {j : Fin g.bodyCount} {v : Fin n} (cross : NativeShortestDependencies.Crossing g dist j v)
    (sender : Writer C cross.tail (dist cross.tail)) {role : Role}
    (active : NativeActivePropagation.ActiveHead role)
    (cover : NativeSelectedPaths.CoversSite C ⟨cross.head,role⟩)
    (raw : NativeSoftDemand.RawOrder C sender.seen ⟨cross.head,role⟩
      ((NativeRoles.baselines g dist metric).baseline (Address.index ⟨cross.head,role⟩).val)) :
    NativeSoftDemand.DirectLayout C metric cross sender role where
  bound := NativeActivePropagation.candidate g (dist cross.tail) (weight es cross.id) ⟨cross.head,role⟩
  scalar := le_rfl
  covers := cover
  placement := by
    cases raw with
    | later before => exact .later before
    | shared same nonnegative allocated strict =>
      have distinct : (⟨cross.tail,sender.clock⟩ : Address n) ≠ ⟨cross.head,role⟩ := by
        intro equal
        exact cross.outside (congrArg (g.owner.get) (congrArg Address.site equal) |>.trans cross.inside)
      have edgePrice : weight es cross.id = cross.weight := by
        obtain ⟨row,stored,amount,_⟩ := cross.edge
        exact (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans amount
      have tight : (dist cross.head : ℝ) ≤ (dist cross.tail : ℝ) + (weight es cross.id : ℝ) := by
        rw [edgePrice]
        exact_mod_cast cross.first.symm.le
      have phase := active_phase (g := g) metric cross.head active
      have exactLower : ((NativeRoles.baselines g dist metric).distance
          ((NativeRoles.baselines g dist metric).vertex (Address.index ⟨cross.head,role⟩).val) : ℝ) ≤
            (dist cross.tail : ℝ)+(weight es cross.id : ℝ) := by
        simpa only [NativeRoles.baselines,NativeRoles.Address.decode_index] using tight
      have ordinary := (NativeRoles.baselines g dist metric).ordinary
        (Address.index ⟨cross.head,role⟩).val ((dist cross.tail : ℝ)+(weight es cross.id : ℝ)) exactLower
      rw [phase] at ordinary
      exact .shared same nonnegative distinct allocated (strict.le.trans ordinary)
  rawOrder shared := by
    cases raw with
    | later before => rw [shared] at before; exact (Nat.lt_irrefl _ before).elim
    | shared _ _ _ strict => exact strict

end UndirectedSSSP.NativeCrossingPayments
