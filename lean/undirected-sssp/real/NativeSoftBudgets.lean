import NativeSoftDemand
import NativeShellBudgets

/-! The paper's low/high classifier and outgoing deadlines use the
actual hard hosts and envelopes. These are proof values. Native role
registration and the calendar do not inspect shortest distances. -/

noncomputable section

namespace UndirectedSSSP.NativeSoftBudgets

open scoped NNReal
open NativeCuts (Clock)
open NativeRoles (Address Role)
open NativeSelectedPaths (Context Seen CoversSite graph hard initial)
open NativeExteriorWriters (cache late)
open NativeShortestDependencies (radius)
open NativeDemandInduction (Outgoing weight)
open NativeSoftDemand (Classification Host Metric HardKey LowClock RawDeadline terminalRole useEarly)
open NativeReadyActivation (J)
open NativePassiveReceipts (Program)
open ProxyCalendar.ObservedForest (barrier Nonnegative)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}

abbrev data (g : HardeningPipeline.Geometry es p) (v : Fin n) := (cache g).get v

def classifier (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) : Classification g dist where
  low v := decide ((dist (Host g v) : ℝ) ≤ (dist v : ℝ) + (radius g v : ℝ) / 64)
  hosts v low := by
    have before := of_decide_eq_true low
    change (dist (Host g v) : ℝ) ≤ (dist v : ℝ) + (radius g v : ℝ) / 64 at before
    have bound : (dist (Host g v) : ℝ) + (dist (Host g v) : ℝ) + (dist (Host g v) : ℝ) ≤
        (dist v : ℝ) + (dist v : ℝ) + (dist v : ℝ) + (radius g v : ℝ) := by
      linarith [(radius g v).coe_nonneg]
    exact_mod_cast bound

theorem low_iff (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (v : Fin n) :
    (classifier g dist).low v = true ↔ (dist (Host g v) : ℝ) ≤ (dist v : ℝ) + (radius g v : ℝ) / 64 := by
  change decide ((dist (Host g v) : ℝ) ≤ (dist v : ℝ) + (radius g v : ℝ) / 64) = true ↔ _
  simp only [decide_eq_true_eq]

theorem high_iff (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (v : Fin n) :
    (classifier g dist).low v = false ↔ (dist v : ℝ) + (radius g v : ℝ) / 64 < (dist (Host g v) : ℝ) := by
  change decide ((dist (Host g v) : ℝ) ≤ (dist v : ℝ) + (radius g v : ℝ) / 64) = false ↔ _
  simp only [decide_eq_false_iff_not, not_le]

private theorem radius_read (g : HardeningPipeline.Geometry es p) (v : Fin n) : (data g v).radius = radius g v := by
  simp only [NativeRoles.table_read]

structure EnvelopeCaps (g : HardeningPipeline.Geometry es p) (v : Fin n) : Prop where
  passive : (data g v).envelope.a.eval ≤ (data g v).envelope.beta
  beta : (data g v).envelope.beta ≤ 2 * ((data g v).radius : ℝ) / 1048576
  active : (data g v).envelope.b.eval ≤ 16 * ((data g v).radius : ℝ) / 1048576

/-- The actual cached geometry supplies all envelope bounds for the
dyadic constants used by the low and high physical gates. -/
theorem compiled_caps (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0)
    (scale : ℝ≥0 → ℝ≥0) (ratio : ∀ q, (scale q : ℝ) = (q : ℝ) / (2 * 1048576)) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    let I := NativeGrouping.hardeningInput (HardeningPipeline.edges es) g.stage.old.label k d hd G A multiplier 1048576
    I.Constants → ∀ v (j : Fin g.bodyCount), g.owner.get v = some j → EnvelopeCaps g v := by
  intro g I constants v j owner
  obtain ⟨_,a,b,_,c⟩ := NativeShellBudgets.geometry_envelope_bounds p pos hk d hd G A multiplier 1048576
    scale ratio (by norm_num) v constants j owner
  refine ⟨a,?_,?_⟩
  · rw [radius_read]
    exact b
  · rw [radius_read]
    exact c

def lowLimit (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (v : Fin n) : ℝ :=
  (dist v : ℝ) + 2 * ((data g v).radius : ℝ) / 64

def deadline (C : Context g) (dist : Fin n → ℝ≥0) : NativeDemandPrices.Deadline (g := g) dist :=
  fun {v} req =>
    if (data g v).hard then (dist v : ℝ)
    else if (classifier g dist).low v then lowLimit g dist v
    else (dist v : ℝ) + (NativeRoles.phase (cache g) ⟨v,terminalRole C (classifier g dist) req⟩).offset

theorem deadline_hard (C : Context g) (dist : Fin n → ℝ≥0) {v : Fin n}
    (req : Outgoing (g := g) dist v) (marked : (data g v).hard = true) :
    deadline C dist req = (dist v : ℝ) := by simp [deadline,marked]

theorem deadline_low (C : Context g) (dist : Fin n → ℝ≥0) {v : Fin n}
    (req : Outgoing (g := g) dist v) (soft : (data g v).hard = false)
    (classified : (classifier g dist).low v = true) :
    deadline C dist req = lowLimit g dist v := by simp [deadline,soft,classified]

theorem deadline_high (C : Context g) (dist : Fin n → ℝ≥0) {v : Fin n}
    (req : Outgoing (g := g) dist v) (soft : (data g v).hard = false)
    (classified : (classifier g dist).low v = false) :
    deadline C dist req =
      (dist v : ℝ) + (NativeRoles.phase (cache g) ⟨v,terminalRole C (classifier g dist) req⟩).offset := by
  simp [deadline,soft,classified]

theorem high_scalar (C : Context g) (dist : Fin n → ℝ≥0) {v x : Fin n} {w : ℝ≥0}
    (req : Outgoing (g := g) dist v) (soft : (data g v).hard = false)
    (classified : (classifier g dist).low v = false) (tight : dist x + w = dist v) :
    NativeActivePropagation.candidate g (dist x) w ⟨v,terminalRole C (classifier g dist) req⟩ = deadline C dist req := by
  have paid : (dist x : ℝ) + (w : ℝ) = (dist v : ℝ) := by exact_mod_cast tight
  rw [deadline_high C dist req soft classified,NativeActivePropagation.candidate,paid]

theorem wake_scalar (dist : Fin n → ℝ≥0) {v : Fin n}
    (low : (classifier g dist).low v = true) (amount : EnvelopeCaps g v) :
    NativeLowActivation.wakePrice g (dist (Host g v)) v ≤ lowLimit g dist v := by
  have arose := (low_iff g dist v).mp low
  rw [← radius_read g v] at arose
  unfold lowLimit NativeLowActivation.wakePrice
  linarith [amount.beta,(data g v).radius.coe_nonneg]

/-- This local placement refers only to the hard and late typed
addresses, and the barrier from the actual earlier hard station. -/
inductive HookPlacement (C : Context g) (dist : Fin n → ℝ≥0) (v : Fin n) : Prop
  | forward (before : C.placed.root (hard (Host g v)) < C.placed.root (late v))
  | shared (same : C.placed.root (late v) = C.placed.root (hard (Host g v)))
      (nonnegative : ∀ host : NativeDemandInduction.HardRead C dist (Host g v), Nonnegative host.seen.rootRun.job.tree)
      (allocated : ∀ host : NativeDemandInduction.HardRead C dist (Host g v), ∀ site,
        host.seen.rootRun.job.location.handle site = some (late v) → host.seen.rootRun.job.location.address (late v) = site)
      (localGap : ∀ host : NativeDemandInduction.HardRead C dist (Host g v),
        barrier host.seen.sample.reading.address (host.seen.rootRun.job.location.address (late v)) ≤
          ((data g v).radius : ℝ) / 64)

def lowClock (C : Context g) (dist : Fin n → ℝ≥0) {v : Fin n}
    (low : (classifier g dist).low v = true) (amount : EnvelopeCaps g v)
    (cover : CoversSite C (late v)) (placed : HookPlacement C dist v) :
    LowClock C dist (HardKey C dist) v where
  bound := lowLimit g dist v
  scalar := wake_scalar dist low amount
  covers := cover
  placement host key := by
    cases placed with
    | forward before => exact .later before
    | shared same nonnegative allocated gap =>
      have different : hard (Host g v) ≠ late v := by
        intro equality
        cases congrArg Address.role equality
      refine .shared same (nonnegative host) different (allocated host) ?_
      have upper := (low_iff g dist v).mp low
      rw [← radius_read g v] at upper
      have time : host.seen.record.1.key = (dist (Host g v) : ℝ) := key
      unfold lowLimit
      linarith [gap host]

/-- Compile-time separation of a passive ticket and its real receiver.
The bound depends only on their chosen local placement. -/
def RawGap (C : Context g) (head ticket : Address n) (bound : ℝ) : Prop :=
  ∀ seen : Seen C head, let loc := seen.rootRun.job.location
    loc.ports.ticketRoot ticket < loc.ports.root ∨
      (loc.ports.ticketRoot ticket = loc.ports.root ∧
        barrier (loc.address (loc.ports.ticket ticket)) seen.sample.reading.address ≤ bound)

private theorem adjusted (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) {head ticket : Address n} (seen : Seen C head) (soft : ticket.role ≠ .hard) :
    ∃ bottom : ℝ, seen.rootRun.job.location.ports.adjust ticket (program.truth ticket) =
      PhysicalPrices.passive (dist ticket.site) (data g ticket.site).radius (data g ticket.site).envelope.a.eval bottom := by
  have truth : program.truth ticket = dist ticket.site :=
    le_antisymm ((program.metric ticket).2 _ (metric ticket.site).1) ((metric ticket.site).2 _ (program.metric ticket).1)
  have present := (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) seen.rootRun seen.opened).1
  obtain ⟨bottom,ports⟩ := C.ports seen.rootRun.job present
  refine ⟨bottom ticket,?_⟩
  rw [ports,truth]
  change NativeRoles.adjusted (cache g) bottom ticket (dist ticket.site) = _
  obtain ⟨q,r⟩ := ticket
  cases r <;> first | rfl | exact (soft rfl).elim

private theorem j_floor {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist) (v : Fin n) :
    (NativeRoles.baselines g dist metric).baseline (J v).index.val =
      (dist (Host g v) : ℝ) - (data g v).envelope.b.eval := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl

private theorem e_floor {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist) (v : Fin n) :
    (NativeRoles.baselines g dist metric).baseline (Address.index ⟨v,.early⟩).val =
      (dist (Host g v) : ℝ) - 16 * (data g v).envelope.beta := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl

private theorem h_floor {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist) (v : Fin n) :
    (NativeRoles.baselines g dist metric).baseline (late v).index.val =
      (dist (Host g v) : ℝ) + 16 * (data g v).envelope.beta := by
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index]
  rfl

private theorem high_gap (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) {v : Fin n} {active passive : Role} (soft : passive ≠ .hard)
    (gap : RawGap C ⟨v,active⟩ ⟨v,passive⟩ (2 * ((data g v).radius : ℝ) / 65536))
    (floor : ∀ b : ℝ,
      PhysicalPrices.passive (dist v) (data g v).radius (data g v).envelope.a.eval b +
        2 * ((data g v).radius : ℝ) / 65536 ≤ (NativeRoles.baselines g dist metric).baseline (Address.index ⟨v,active⟩).val) :
    RawDeadline C metric program ⟨v,active⟩ ⟨v,passive⟩ := by
  intro seen
  apply (gap seen).imp_right
  intro ⟨same,paid⟩
  obtain ⟨bottom,exactPrice⟩ := adjusted C metric program seen (ticket := ⟨v,passive⟩) soft
  exact ⟨same,by
    rw [exactPrice]
    exact (add_le_add_right paid _).trans (floor bottom)⟩

/-- A first-group callback's actual static host baseline is enough
to admit its separately priced passive receipt. -/
theorem sentinel_raw (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) {v : Fin n} (positive : 0 < (data g v).radius)
    (high : (classifier g dist).low v = false) (amount : EnvelopeCaps g v)
    (gap : RawGap C (J v) ⟨v,.receipt⟩ (2 * ((data g v).radius : ℝ) / 65536)) :
    RawDeadline C metric program (J v) ⟨v,.receipt⟩ := by
  apply high_gap C metric program (by decide) gap
  intro bottom
  rw [j_floor metric]
  have relation := (high_iff g dist v).mp high
  rw [← radius_read g v] at relation
  exact (PhysicalPrices.high_gate (by exact_mod_cast positive) relation amount.beta amount.passive amount.active (m := bottom)).1

/-- Keeping E at its first adjusted coordinate leaves enough slack to
admit its own terminal clone at the real E callback. -/
theorem early_raw (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) {v : Fin n} (positive : 0 < (data g v).radius)
    (high : (classifier g dist).low v = false) (amount : EnvelopeCaps g v)
    (gap : RawGap C ⟨v,.early⟩ ⟨v,.earlyClone⟩ (2 * ((data g v).radius : ℝ) / 65536)) :
    RawDeadline C metric program ⟨v,.early⟩ ⟨v,.earlyClone⟩ := by
  apply high_gap C metric program (by decide) gap
  intro bottom
  rw [e_floor metric]
  have relation := (high_iff g dist v).mp high
  rw [← radius_read g v] at relation
  exact (PhysicalPrices.high_gate (by exact_mod_cast positive) relation amount.beta amount.passive amount.active (m := bottom)).2

private theorem reversed_arm {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist) (v : Fin n) :
    (dist v : ℝ) ≤ (dist (Host g v) : ℝ) + ((data g v).radius : ℝ) := by
  have walk := (NativeRoles.host_sound g v).2
  have best := (metric v).2 _ ((metric (Host g v)).1.append walk)
  exact_mod_cast best

/-- A compatible late clone placed ahead of its own real H callback
always has a sufficient raw deadline, regardless of the clock donor. -/
theorem late_raw (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) {v : Fin n} (envelope : (data g v).envelope.a.eval ≤ (data g v).envelope.beta)
    (gap : RawGap C (late v) ⟨v,.lateClone⟩ 0) :
    RawDeadline C metric program (late v) ⟨v,.lateClone⟩ := by
  intro seen
  apply (gap seen).imp_right
  intro ⟨same,paid⟩
  obtain ⟨bottom,exactPrice⟩ := adjusted C metric program seen (ticket := ⟨v,.lateClone⟩) (by change Role.lateClone ≠ .hard; decide)
  refine ⟨same,?_⟩
  rw [exactPrice,h_floor metric]
  unfold PhysicalPrices.passive
  linarith [PhysicalPrices.debt_nonneg bottom ((data g v).radius : ℝ),NativeDelays.cached_beta_nonneg g v,
    reversed_arm (g := g) metric v]

def sentinelLimit (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (v : Fin n) : ℝ :=
  (dist v : ℝ) + (NativeRoles.phase (cache g) (J v)).offset

/-- The two prescribed local movements and the real inherited
passive memory pay the same-container catch-up directly. -/
theorem container_catchup (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) {x y : Fin n} {limit : Fin n → ℝ}
    (current : NativeReadyActivation.Served C dist limit x) (amount : EnvelopeCaps g y)
    (moves : let loc := current.event.rootRun.job.location
      barrier (loc.address (loc.ports.ticket ⟨y,.receipt⟩)) current.event.sample.reading.address +
        barrier current.event.sample.reading.address (loc.address (J y)) ≤
          4 * ((data g y).radius : ℝ) / 65536) :
    let loc := current.event.rootRun.job.location
    let ticket : Address n := ⟨y,.receipt⟩
    loc.ports.adjust ticket (program.truth ticket) +
      barrier (loc.address (loc.ports.ticket ticket)) current.event.sample.reading.address +
      barrier current.event.sample.reading.address (loc.address (J y)) ≤ sentinelLimit g dist y := by
  obtain ⟨bottom,exactPrice⟩ := adjusted C metric program current.event (ticket := ⟨y,.receipt⟩)
    (by change Role.receipt ≠ .hard; decide)
  dsimp only
  rw [exactPrice]
  change PhysicalPrices.passive (dist y) (data g y).radius (data g y).envelope.a.eval bottom + _ + _ ≤
    (dist y : ℝ) + (((data g y).radius : ℝ) - (data g y).envelope.b.eval)
  unfold PhysicalPrices.passive
  linarith [moves,PhysicalPrices.debt_nonneg bottom ((data g y).radius : ℝ),amount.passive,amount.beta,
    amount.active,(data g y).radius.coe_nonneg]

/-- Pay the first tight interior step after a low station. The old
edge obstacle and both permitted endpoint movements are bounded in
terms of the actual original edge and cached endpoint radii. -/
theorem low_to_sentinel {dist : Fin n → ℝ≥0} {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : OriginalOutput.Incident (graph es) i x w y) (tight : dist x + w = dist y)
    (amount : EnvelopeCaps g y) {key gap : ℝ} (actual : key ≤ lowLimit g dist x)
    (movement : gap ≤ max (((w : ℝ) + (data g x).radius + (data g y).radius) / 786432)
      (max (2 * ((data g x).radius : ℝ) / 65536) (2 * ((data g y).radius : ℝ) / 65536))) :
    key + gap ≤ sentinelLimit g dist y := by
  have lipschitz : ((data g x).radius : ℝ) ≤ ((data g y).radius : ℝ) + (w : ℝ) := by
    rw [radius_read,radius_read]
    exact_mod_cast NativeShortestDependencies.radius_le_of_edge g edge
  have positiveW : (0:ℝ) ≤ (w : ℝ) := w.coe_nonneg
  have smallGap : gap ≤ ((w : ℝ) + (data g y).radius) / 32768 := movement.trans (max_le
    (by linarith [(data g y).radius.coe_nonneg]) (max_le (by linarith) (by linarith)))
  have exact : (dist x : ℝ) + (w : ℝ) = (dist y : ℝ) := by exact_mod_cast tight
  change key ≤ (dist x : ℝ) + 2 * ((data g x).radius : ℝ) / 64 at actual
  change key + gap ≤ (dist y : ℝ) + (((data g y).radius : ℝ) - (data g y).envelope.b.eval)
  linarith [amount.active,(data g y).radius.coe_nonneg]

/-- Terminal scalar phases are at least the bare sentinel phase in
the terminal's native memory. -/
theorem terminal_above_sentinel (C : Context g) (dist : Fin n → ℝ≥0) {v : Fin n}
    (req : Outgoing (g := g) dist v) (soft : (data g v).hard = false)
    (high : (classifier g dist).low v = false)
    (bound : 8 * (data g v).envelope.beta ≤ (data g v).envelope.b.eval) :
    sentinelLimit g dist v ≤ deadline C dist req := by
  rw [deadline_high C dist req soft high]
  unfold terminalRole
  split
  · change (dist v : ℝ) + (((data g v).radius : ℝ) - (data g v).envelope.b.eval) ≤
      (dist v : ℝ) + (((data g v).radius : ℝ) - 8 * (data g v).envelope.beta)
    linarith
  · change (dist v : ℝ) + (((data g v).radius : ℝ) - (data g v).envelope.b.eval) ≤
      (dist v : ℝ) + (((data g v).radius : ℝ) + 16 * (data g v).envelope.beta)
    linarith [NativeDelays.cached_beta_nonneg g v]

end UndirectedSSSP.NativeSoftBudgets
