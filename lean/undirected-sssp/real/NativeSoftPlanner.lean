import NativeActivePayments
import NativeCrossingPayments

/-! Compile a selected high route into real ready steps from the
installed job geometry. Matching and root ownership use the actual
typed observations. The same-container choice inspects the bank. -/

noncomputable section

namespace UndirectedSSSP.NativeSoftPlanner

open scoped NNReal
open NativeRoles (Address Role)
open NativeSelectedPaths (Context Seen CoversSite graph initial)
open NativeExteriorWriters (cache input Writer)
open NativeReadyActivation (J receipt Served ReadySend SameContainer Step Suffix)
open NativePassiveReceipts (Program)
open NativeSoftDemand (Metric Classification Paid RawDeadline)
open NativeSoftBudgets (data EnvelopeCaps RawGap)
open NativeActivePayments (Charge limit)
open NativeActivePropagation (ClockPlacement)
open NativeBodyPaths (BodySite)
open NativeReadyRegistration (OwnedHandles)
open RawRetirement (Protected)
open OriginalOutput (Incident)
open ProxyCalendar.ObservedForest (Nonnegative barrier)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount}

abbrev Job (n : Nat) := NativeRootForest.Job (Address n) (Address n)

structure Jobs (C : Context g) : Prop where
  owned : OwnedHandles C
  nonnegative : ∀ job ∈ C.jobs, Nonnegative job.tree
  inverse : ∀ job ∈ C.jobs, ∀ site a, job.location.handle site = some a → job.location.address a = site

private theorem job_mem {C : Context g} {a : Address n} (seen : Seen C a) : seen.rootRun.job ∈ C.jobs :=
  (NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) seen.rootRun seen.opened).1

private theorem site_eq {C : Context g} (jobs : Jobs C) {a : Address n} (seen : Seen C a) :
    seen.rootRun.job.location.address a = seen.sample.reading.address :=
  jobs.inverse seen.rootRun.job (job_mem seen) _ _
    (seen.logged.assigned.trans (congrArg some seen.handle))

private theorem home_ticket {C : Context g} {a : Address n} (seen : Seen C a) (t : Address n) :
    seen.rootRun.job.location.ports.ticketRoot t = C.placed.root t := by
  obtain ⟨bottom,ports⟩ := C.ports seen.rootRun.job (job_mem seen)
  rw [ports]
  rfl

private theorem ticket_addr {C : Context g} {a : Address n} (seen : Seen C a) (t : Address n) :
    seen.rootRun.job.location.ports.ticket t = t := by
  obtain ⟨bottom,ports⟩ := C.ports seen.rootRun.job (job_mem seen)
  rw [ports]
  rfl

structure RawPosition (C : Context g) (head ticket : Address n) (gap : ℝ) : Prop where
  before : C.placed.root ticket ≤ C.placed.root head
  shared : ∀ job ∈ C.jobs, job.id = C.placed.root head → C.placed.root ticket = C.placed.root head →
    barrier (job.location.address ticket) (job.location.address head) ≤ gap

/-- The typed gap is obtained from the static slot barrier, with the
actual recorded address supplied by the job inversion invariant. -/
theorem RawPosition.measured {C : Context g} (jobs : Jobs C) {head ticket : Address n} {gap : ℝ}
    (position : RawPosition C head ticket gap) : RawGap C head ticket gap := by
  intro seen
  dsimp only
  rw [home_ticket seen,ticket_addr seen,← site_eq jobs seen]
  change C.placed.root ticket < seen.rootRun.job.id ∨
    (C.placed.root ticket = seen.rootRun.job.id ∧ _)
  rw [seen.home]
  rcases lt_or_eq_of_le position.before with earlier | same
  · exact .inl earlier
  · exact .inr ⟨same,position.shared _ (job_mem seen) seen.home same⟩

/-- The static position data for a high sentinel and its separate
passive receipt. No callback or retired value is an input. -/
structure SentinelLayout (C : Context g) (dist : Fin n → ℝ≥0) (j : Fin g.bodyCount) : Prop where
  jobs : Jobs C
  positive : ∀ y, BodySite g j y → 0 < (data g y).radius
  caps : ∀ y, BodySite g j y → EnvelopeCaps g y
  cover : ∀ y, BodySite g j y → CoversSite C (J y)
  receiptPosition : ∀ y, BodySite g j y →
    RawPosition C (J y) (receipt y) (2 * ((data g y).radius : ℝ) / 65536)

theorem SentinelLayout.due {C : Context g} (layout : SentinelLayout C dist j)
    (metric : Metric (s := s) (es := es) dist) (program : Program C.rows s) {y : Fin n}
    (body : BodySite g j y) (high : (NativeSoftBudgets.classifier g dist).low y = false) :
    RawDeadline C metric program (J y) (receipt y) :=
  NativeSoftBudgets.sentinel_raw C metric program (layout.positive y body) high (layout.caps y body)
    ((layout.receiptPosition y body).measured layout.jobs)

private theorem scope_trans {C : Context g} {a b c : Fin n} (first : SameContainer C a b)
    (last : SameContainer C b c) : SameContainer C a c :=
  ⟨first.1.trans last.1,first.2.1.trans last.2.1,first.2.2.trans last.2.2⟩

/-- Geometry for one selected physical interior step. Its band and
root data are fixed before proofs about the observed callback; the
local barrier test applies to each actual member of a source group. -/
structure Link (C : Context g) (bottom : Fin n → ℝ) (x y : Fin n) (w : ℝ≥0) : Prop where
  rootOrder : C.placed.root (J x) ≤ C.placed.root (J y)
  reuseCost : SameContainer C x y → Charge g bottom x y w 0
  portalCost : ∀ job ∈ C.jobs, job.id = C.placed.root (J x) → C.placed.root (J x) = C.placed.root (J y) →
    ∀ observer, SameContainer C observer x →
      C.placed.container (J x) ≠ C.placed.container (J y) →
      Charge g bottom x y w (barrier (job.location.address (J observer)) (job.location.address (J y)))
  containerCost : ∀ job ∈ C.jobs, job.id = C.placed.root (J x) → SameContainer C x y →
    ∀ observer, SameContainer C observer x →
      let loc := job.location
      barrier (loc.address (receipt y)) (loc.address (J observer)) +
        barrier (loc.address (J observer)) (loc.address (J y)) ≤ 4 * ((data g y).radius : ℝ) / 65536

private theorem registered_edge {C : Context g} {x y : Fin n} (send : ReadySend C dist x (J y)) :
    Incident (graph es) send.id x ((input es).get send.id).weight y :=
  Eq.mp (congrArg (fun a => Incident (graph es) send.id a ((input es).get send.id).weight y)
    (congrArg Address.site send.donor)) send.edge

theorem Link.advance {C : Context g} {bottom : Fin n → ℝ} {x y : Fin n}
    (layout : SentinelLayout C dist j) (send : ReadySend C dist x (J y))
    (link : Link C bottom x y ((input es).get send.id).weight)
    (metric : Metric (s := s) (es := es) dist) (calibration : NativeSeenPrices.Calibrated C dist metric)
    (program : Program C.rows s) (paid : Paid program) (chosen : Protected program.seed program.leg (receipt y))
    (tail : BodySite g j x) (head : BodySite g j y)
    (high : (NativeSoftBudgets.classifier g dist).low y = false)
    (current : Served C dist (limit g dist bottom) x)
    (registered : NativeSoftDemand.ReadyDispatch send current) :
    NativeReadyActivation.Advancement (metric := metric) program send current := by
  let seen := current.event
  let job := seen.rootRun.job
  have site := site_eq layout.jobs seen
  have source : job.id = C.placed.root (J x) := seen.home.trans current.scope.1
  have nonnegative := layout.jobs.nonnegative job (job_mem seen)
  have inverse := layout.jobs.inverse job (job_mem seen)
  have price : send.price ≤ limit g dist bottom y := send.price_at_head.trans_le (NativeActivePayments.sentinel_le g dist bottom y)
  have cover := layout.cover y head
  have due := layout.due metric program head high
  rcases lt_or_eq_of_le link.rootOrder with later | same
  · exact .transmit registered.matching (.later (current.scope.1.trans_lt later)) registered.handles price cover due
  by_cases common : C.placed.container (J x) = C.placed.container (J y)
  · have sameBody : ((cache g).get x).body = ((cache g).get y).body := tail.2.trans head.2.symm
    have mount : SameContainer C x y := ⟨same,common,sameBody⟩
    have passHome : job.location.ports.ticketRoot (receipt y) ≤ job.id := by
      rw [home_ticket seen,source,same]
      exact (layout.receiptPosition y head).before
    have gain := NativeActivePayments.step_paid (registered_edge send) send.tight tail head bottom (link.reuseCost mount)
    have movement : barrier (job.location.address (job.location.ports.ticket (receipt y))) seen.sample.reading.address +
        barrier seen.sample.reading.address (job.location.address (J y)) ≤ 4*((data g y).radius : ℝ)/65536 := by
      rw [ticket_addr seen,← site]
      exact link.containerCost job (job_mem seen) source mount current.observer current.scope
    exact NativeActivePayments.same_container C bottom metric calibration current send program paid chosen due passHome
      (scope_trans current.scope mount) (by simpa only [add_zero] using gain) nonnegative
      (fun position assigned => inverse position _ assigned) (layout.caps y head) movement registered cover
  · have offset : C.placed.root (J y) = C.placed.root (J current.observer) := same.symm.trans current.scope.1.symm
    have different : J current.observer ≠ J y := by
      intro equal
      exact common (current.scope.2.1.symm.trans (congrArg C.placed.container equal))
    have dueGap := link.portalCost job (job_mem seen) source same current.observer current.scope common
    rw [site] at dueGap
    have clock := NativeActivePayments.shared_clock C bottom current send tail head offset nonnegative different
      (fun position assigned => inverse position _ assigned) dueGap
    exact .transmit registered.matching clock registered.handles price cover due

/-- The native planner follows the selected numbered suffix.
The only choices are static geometry and actual ready-state tests. -/
theorem suffix (C : Context g) (ready : C.ready = NativeReadyIds.placements g C.placed)
    (metric : Metric (s := s) (es := es) dist) (calibration : NativeSeenPrices.Calibrated C dist metric)
    (positive : ∀ i, 0 < (es i).cost) (layout : SentinelLayout C dist j)
    (bottom : Fin n → ℝ) (program : Program C.rows s) (paid : Paid program)
    {x y : Fin n} (route : NativeHighRoute.Route g dist (NativeSoftBudgets.classifier g dist) j x y)
    (selected : ∀ q ∈ route.targets, Protected program.seed program.leg q)
    (links : ∀ {u v : Fin n} {i : Fin m}, BodySite g j u → BodySite g j v →
      Incident (graph es) i u ((input es).get i).weight v → dist u + ((input es).get i).weight = dist v →
      Link C bottom u v ((input es).get i).weight) :
    Suffix C dist metric (limit g dist bottom) program x y := by
  induction route with
  | stop => exact .empty x
  | @snoc u v prior i tail head high edge tight ih =>
    have earlier : ∀ q ∈ prior.targets, Protected program.seed program.leg q :=
      fun q found => selected q (List.mem_append_left _ found)
    have next := selected (receipt v) (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨send,identifier,root,body,container⟩ := NativeReadyIds.selected_send C ready dist tail head
      i edge (positive i) tight (.inl rfl)
    have link : Link C bottom u v ((input es).get send.id).weight := by
      rw [identifier]
      exact links tail head edge tight
    refine .snoc (ih earlier) ⟨send,next,fun current => ?_⟩
    have registered := NativeReadyRegistration.dispatch C layout.jobs.owned send current root body container
    exact link.advance layout send metric calibration program paid next tail head high current registered

/-- The terminal's real H last slot or frozen E slot uses its own
typed root and position while the preceding observer remains in the
source sentinel group. -/
structure TerminalLink (C : Context g) (bottom : Fin n → ℝ) (x : Fin n) (target : Address n) (w : ℝ≥0) : Prop where
  rootOrder : C.placed.root (J x) ≤ C.placed.root target
  cost : ∀ job ∈ C.jobs, job.id = C.placed.root (J x) → C.placed.root (J x) = C.placed.root target →
    ∀ observer, SameContainer C observer x →
      Charge g bottom x target.site w (barrier (job.location.address (J observer)) (job.location.address target))

theorem TerminalLink.clock {C : Context g} {bottom : Fin n → ℝ} {x v : Fin n} {role : Role}
    (jobs : Jobs C) (current : Served C dist (limit g dist bottom) x)
    (send : ReadySend C dist x ⟨v,role⟩) (link : TerminalLink C bottom x ⟨v,role⟩ ((input es).get send.id).weight)
    (tail : BodySite g j x) (head : BodySite g j v) (terminal : role ≠ .sentinel)
    {cap : ℝ} (room : limit g dist bottom v ≤ cap) : ClockPlacement C current.event ⟨v,role⟩ cap := by
  let seen := current.event
  let job := seen.rootRun.job
  have source : job.id = C.placed.root (J x) := seen.home.trans current.scope.1
  rcases lt_or_eq_of_le link.rootOrder with later | same
  · exact .later (current.scope.1.trans_lt later)
  have edge := Eq.mp (congrArg (fun a => Incident (graph es) send.id a ((input es).get send.id).weight v)
    (congrArg Address.site send.donor)) send.edge
  have gap := link.cost job (job_mem seen) source same current.observer current.scope
  rw [site_eq jobs seen] at gap
  have paid := NativeActivePayments.step_paid edge send.tight tail head bottom gap
  have separate : J current.observer ≠ (⟨v,role⟩ : Address n) := fun eq => terminal (congrArg Address.role eq).symm
  exact .shared (same.symm.trans current.scope.1.symm) (jobs.nonnegative job (job_mem seen)) separate
    (fun site assigned => jobs.inverse job (job_mem seen) site _ assigned)
    (((add_le_add current.key le_rfl).trans paid).trans room)

private theorem native_limit (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0)
    (bottom : Fin n → ℝ) (v : Fin n) (native : bottom v ≤ NativePassivePayments.r g v) :
    limit g dist bottom v = NativeSoftBudgets.sentinelLimit g dist v := by
  have radius : NativePassivePayments.r g v = ((data g v).radius : ℝ) := by
    change NativePassivePayments.r g v = (((cache g).get v).radius : ℝ)
    rw [NativeRoles.table_read]
  unfold limit PhysicalPrices.active
  rw [PhysicalPrices.native_debt native,add_zero,radius]
  change (dist v : ℝ)+(data g v).radius-(data g v).envelope.b.eval =
    (dist v : ℝ)+((data g v).radius-(data g v).envelope.b.eval)
  ring

/-- Run the planned sentinel sequence and the original final edge to
a real high E or H. The final protected clone is read at that
callback, and its key stays within the selected outgoing deadline. -/
theorem finish_high (C : Context g) (ready : C.ready = NativeReadyIds.placements g C.placed)
    (metric : Metric (s := s) (es := es) dist) (calibration : NativeSeenPrices.Calibrated C dist metric)
    (positive : ∀ i, 0 < (es i).cost) (layout : SentinelLayout C dist j)
    (bottom : Fin n → ℝ) (program : Program C.rows s) (paid : Paid program)
    {first last v : Fin n} (route : NativeHighRoute.Route g dist (NativeSoftBudgets.classifier g dist) j first last)
    (selected : ∀ q ∈ route.targets, Protected program.seed program.leg q)
    (links : ∀ {u z : Fin n} {i : Fin m}, BodySite g j u → BodySite g j z →
      Incident (graph es) i u ((input es).get i).weight z → dist u + ((input es).get i).weight = dist z →
      Link C bottom u z ((input es).get i).weight)
    (start : Served C dist (limit g dist bottom) first)
    (req : NativeDemandInduction.Outgoing (g := g) dist v) (high : (NativeSoftBudgets.classifier g dist).low v = false)
    (i : Fin m) (edge : Incident (graph es) i last ((input es).get i).weight v)
    (tight : dist last + ((input es).get i).weight = dist v) (tail : BodySite g j last) (head : BodySite g j v)
    (native : bottom v ≤ NativePassivePayments.r g v)
    (above : 8*(data g v).envelope.beta ≤ (data g v).envelope.b.eval)
    (lastLink : TerminalLink C bottom last ⟨v,NativeSoftDemand.terminalRole C (NativeSoftBudgets.classifier g dist) req⟩
      ((input es).get i).weight)
    (cover : CoversSite C ⟨v,NativeSoftDemand.terminalRole C (NativeSoftBudgets.classifier g dist) req⟩)
    (clone : Protected program.seed program.leg ⟨v,NativeSoftDemand.terminalClone C (NativeSoftBudgets.classifier g dist) req⟩)
    (raw : RawDeadline C metric program
      ⟨v,NativeSoftDemand.terminalRole C (NativeSoftBudgets.classifier g dist) req⟩
      ⟨v,NativeSoftDemand.terminalClone C (NativeSoftBudgets.classifier g dist) req⟩) :
    ∃ result : Writer C v (dist v), result.source =
      ⟨NativeSoftDemand.terminalClone C (NativeSoftBudgets.classifier g dist) req,
        .terminal ⟨v,NativeSoftDemand.terminalRole C (NativeSoftBudgets.classifier g dist) req⟩⟩ ∧
      result.seen.record.1.key ≤ NativeSoftBudgets.deadline C dist req := by
  let classification := NativeSoftBudgets.classifier g dist
  let role := NativeSoftDemand.terminalRole C classification req
  have active := NativeSoftDemand.terminalRole.active C classification req
  obtain ⟨current⟩ := (suffix C ready metric calibration positive layout bottom program paid route selected links).realize
    calibration paid start
  obtain ⟨send,identifier,root,body,container⟩ := NativeReadyIds.selected_send C ready dist tail head
    i edge (positive i) tight active
  have terminal : role ≠ .sentinel := by
    unfold role NativeSoftDemand.terminalRole
    split <;> decide
  have lastPlacement : TerminalLink C bottom last ⟨v,role⟩ ((input es).get send.id).weight := by
    rw [identifier]
    exact lastLink
  have cap : limit g dist bottom v ≤ NativeSoftBudgets.deadline C dist req := by
    rw [native_limit g dist bottom v native]
    exact NativeSoftBudgets.terminal_above_sentinel C dist req head.1 high above
  have clock := lastPlacement.clock layout.jobs current send tail head terminal cap
  have price : send.price ≤ NativeSoftBudgets.deadline C dist req :=
    (send.price_at_head.trans (NativeSoftBudgets.deadline_high C dist req head.1 high).symm).le
  have registered := NativeReadyRegistration.dispatch C layout.jobs.owned send current root body container
  obtain ⟨writer,_,source,key⟩ := send.mature_terminal current calibration paid _ price registered.matching
    clock registered.handles cover clone raw
  exact ⟨writer,source,key⟩

end UndirectedSSSP.NativeSoftPlanner
