import NativeDemandPrices
import NativeHighCatchup
import NativeLowActivation
import NativeDelays

/-! Adapt the actual last crossing of an original shortest path to
the local soft demand. Low hosts come from the earlier potential
induction. The body receipts come from selected registered raw legs. -/

noncomputable section

namespace UndirectedSSSP.NativeSoftDemand

open scoped NNReal
open NativeCuts (Clock)
open NativeRoles (Address Role)
open NativeSelectedPaths (Context Seen CoversSite graph hard entry)
open NativeExteriorWriters (Writer Eligible input cache late)
open NativeDemandInduction (HardRead Outgoing weight)
open NativeShortestDependencies (Crossing height radius)
open NativeBodyPaths (BodySite BodyWalk)
open NativeActivePropagation (ClockPlacement)
open OriginalOutput (Incident OriginalWalk IsDistance Walk)
open ProxyCalendar.ObservedForest (Nonnegative barrier)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}

abbrev Owners (g : HardeningPipeline.Geometry es p) :=
  ∀ v, g.owner.get v = none ↔ g.stage.hard.get v = true

abbrev Metric (dist : Fin n → ℝ≥0) := ∀ v, IsDistance (graph es) s v (dist v)

abbrev Host (g : HardeningPipeline.Geometry es p) (v : Fin n) := ((cache g).get v).host

/-- Classification is fixed independently of callback outcomes. Its low
case supplies the physical inequality needed for strict host potential. -/
structure Classification (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) where
  low : Fin n → Bool
  hosts : ∀ v, low v = true →
    Protected.triple (dist (Host g v)) ≤ Protected.triple (dist v) + radius g v

private theorem body_site (owners : Owners g) {v : Fin n} {j : Fin g.bodyCount} (h : g.owner.get v = some j) :
    BodySite g j v := by
  have soft : g.stage.hard.get v = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hardV
    have none := (owners v).mpr hardV
    rw [h] at none
    contradiction
  exact ⟨by rw [NativeRoles.table_read]; exact soft,by rw [NativeRoles.table_read]; exact h⟩

private theorem numbered_weight {i : Fin m} {a b : Fin n} {w : ℝ≥0} (edge : Incident (graph es) i a w b) :
    weight es i = w := by
  obtain ⟨actual,read,price,_⟩ := edge
  exact (congrArg OriginalOutput.Edge.weight (Option.some.inj read)).trans price

private theorem positive_edge (positive : ∀ i, 0 < (es i).cost)
    {i : Fin m} {a b : Fin n} {w : ℝ≥0} (edge : Incident (graph es) i a w b) : 0 < w := by
  rw [← numbered_weight edge]
  simpa [weight,input] using positive i

private theorem Crossing.original {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    (c : Crossing g dist j v) : Incident (graph es) c.id c.tail (weight es c.id) c.head :=
  (numbered_weight c.edge).symm ▸ c.edge

private theorem Crossing.tight {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    (c : Crossing g dist j v) : dist c.tail + weight es c.id = dist c.head := by
  rw [numbered_weight c.edge,c.first]

private theorem Crossing.boundary {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    (c : Crossing g dist j v) : NativeRoles.Boundary (cache g) c.tail c.head := by
  apply NativeRoles.boundary_of_apart (cache g)
  simpa only [NativeRoles.table_read,c.inside] using c.outside

private theorem Crossing.entered {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    (c : Crossing g dist j v) : OriginalWalk (graph es) s c.head (dist c.head) :=
  c.first ▸ c.pathToTail.snoc c.edge trivial

private theorem Crossing.interior {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    (c : Crossing g dist j v) (owners : Owners g) : BodyWalk g j c.head v c.rest := by
  have convert {a b : Fin n} {w : ℝ≥0}
      (path : Walk (graph es) (fun x _ y => g.owner.get x = some j ∧ g.owner.get y = some j) a b w) :
      BodyWalk g j a b w := by
    induction path with
    | nil => exact .nil
    | snoc _ edge inside ih => exact .snoc ih edge ⟨body_site owners inside.1,body_site owners inside.2⟩
  exact convert c.suffix

private theorem zero_end (positive : ∀ i, 0 < (es i).cost) {allow : Fin n → Fin m → Fin n → Prop}
    {a b : Fin n} {w : ℝ≥0} (path : Walk (graph es) allow a b w) (cost : w = 0) : a = b := by
  cases path with
  | nil => rfl
  | snoc _ edge _ => exact False.elim ((ne_of_gt (positive_edge positive edge)) (add_eq_zero.mp cost).2)

private theorem walk_height (dist : Fin n → ℝ≥0) (metric : Metric (s := s) (es := es) dist)
    (positive : ∀ i, 0 < (es i).cost)
    {u v : Fin n} {base w : ℝ≥0} (earlier : OriginalWalk (graph es) s u base)
    (path : OriginalWalk (graph es) u v w) (exactPrice : base+w=dist v) :
    height g dist u ≤ height g dist v := by
  induction path with
  | nil => exact le_rfl
  | @snoc a b c w i mid edge _ ih =>
    have seen := earlier.append mid
    have last : OriginalWalk (graph es) a b w := by
      simpa only [zero_add] using (show OriginalWalk (graph es) a b (0+w) from .snoc .nil edge trivial)
    have best : IsDistance (graph es) s b ((base+c)+w) := by
      rw [add_assoc,exactPrice]
      exact metric b
    have beforeBest := BodyAssembly.shortest_prefix seen last best
    have beforeEq : base+c=dist a := le_antisymm (beforeBest.2 _ (metric a).1) ((metric a).2 _ seen)
    have tight : dist a+w=dist b := by rw [← beforeEq,add_assoc,exactPrice]
    exact (ih beforeEq).trans (NativeShortestDependencies.edge_height_lt g dist edge (positive_edge positive edge) tight).le

/-- A low body's positively distant site obtains its real hard host
from the earlier induction, never from a new dynamic assumption. -/
theorem low_host (dist : Fin n → ℝ≥0) {Witness : Fin n → Prop} (classify : Classification g dist) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) {body : Fin g.bodyCount} {x v : Fin n}
    (inBody : BodySite g body x) (lowX : classify.low x = true)
    (upper : height g dist x ≤ height g dist v)
    (prior : ∀ q, g.owner.get q = none → height g dist q < height g dist v → Witness q) :
    Witness (Host g x) := by
  have host := NativeRoles.host_sound g x
  have hostHard : g.stage.hard.get (Host g x) = true := host.1
  have radii : ((cache g).get x).radius = radius g x := by rw [NativeRoles.table_read]
  have hostRadius : radius g (Host g x) = 0 := by
    have fact := NativeDelays.hard_radius_zero g (Host g x)
      (by rw [NativeRoles.table_read]; exact hostHard)
    rw [NativeRoles.table_read] at fact
    exact fact
  have other : Host g x ≠ x := by
    intro same
    have softX : g.stage.hard.get x = false := by simpa only [NativeRoles.table_read] using inBody.1
    rw [same,softX] at hostHard
    contradiction
  have radiusPositive : 0 < radius g x := by
    by_contra! zero
    exact other (zero_end positive host.2 (radii.trans (le_antisymm zero zero_le)))
  exact prior _ ((owners _).mpr hostHard)
    ((NativeShortestDependencies.low_hook_height_lt g dist hostRadius radiusPositive (classify.hosts x lowX)).trans_le upper)

abbrev HighRun (g : HardeningPipeline.Geometry es p) (low : Fin n → Bool) (j : Fin g.bodyCount)
    (a b : Fin n) (w : ℝ≥0) :=
  Walk (graph es) (fun x _ y => BodySite g j x ∧ BodySite g j y ∧ low y = false) a b w

/-- Leave the last low vertex as the start of the high suffix. The high
suffix permits a low starting point and certifies every later head high. -/
inductive LowSplit (g : HardeningPipeline.Geometry es p) (low : Fin n → Bool)
    (j : Fin g.bodyCount) (start : Fin n) : Fin n → ℝ≥0 → Prop
  | high {v w} (first : low start = false) (path : HighRun g low j start v w) : LowSplit g low j start v w
  | lastLow {v w} (x : Fin n) (a b : ℝ≥0) (inside : BodySite g j x) (atLow : low x = true)
      (before : BodyWalk g j start x a) (after : HighRun g low j x v b) (total : a+b=w) :
      LowSplit g low j start v w

theorem split_last_low (low : Fin n → Bool) {j : Fin g.bodyCount} {start v : Fin n} {w : ℝ≥0}
    (first : BodySite g j start) (path : BodyWalk g j start v w) :
    LowSplit g low j start v w := by
  induction path with
  | nil =>
    cases flag : low start
    · exact .high flag .nil
    · exact .lastLow start 0 0 first flag .nil .nil (zero_add 0)
  | @snoc x y a d i before edge within ih =>
    cases flag : low y with
    | true => exact .lastLow y (a+d) 0 within.2 flag (.snoc before edge within) .nil (add_zero _)
    | false =>
      cases ih with
      | high firstHigh prior => exact .high firstHigh (.snoc prior edge ⟨within.1,within.2,flag⟩)
      | lastLow u b q bodyU lowU begun later eq =>
        exact .lastLow u b (q+d) bodyU lowU begun (.snoc later edge ⟨within.1,within.2,flag⟩)
          ((add_assoc _ _ _).symm.trans (congrArg (·+d) eq))

/-- The selected last low's actual host lies earlier than the entire
soft demand, even when the last low is an interior vertex. -/
theorem last_low_host (dist : Fin n → ℝ≥0) {Witness : Fin n → Prop} (metric : Metric (s := s) (es := es) dist)
    (classify : Classification g dist) (owners : Owners g) (positive : ∀ i, 0 < (es i).cost)
    {j : Fin g.bodyCount} {v : Fin n} (cross : Crossing g dist j v)
    {x : Fin n} {a b : ℝ≥0} (inside : BodySite g j x) (lowX : classify.low x = true)
    (before : BodyWalk g j cross.head x a) (after : HighRun g classify.low j x v b)
    (total : a+b=cross.rest)
    (prior : ∀ q, g.owner.get q = none → height g dist q < height g dist v → Witness q) :
    Witness (Host g x) := by
  have walk := (Crossing.entered cross).append before.forget
  have exactPrice : dist cross.head+a+b=dist v := by rw [add_assoc,total,cross.length]
  exact low_host dist classify owners positive inside lowX (walk_height dist metric positive walk after.forget exactPrice) prior

/-- Outgoing geometric eligibility fixes whether the high demand can
use E. All low demands and the remaining high demands use H. -/
def useEarly (C : Context g) {dist : Fin n → ℝ≥0} (classify : Classification g dist)
    {v : Fin n} (req : Outgoing (g := g) dist v) : Bool :=
  !(classify.low v) && NativeRoles.earlyEligible (cache g) C.factor v req.head (weight es req.id)

def terminalRole (C : Context g) {dist : Fin n → ℝ≥0} (classify : Classification g dist)
    {v : Fin n} (req : Outgoing (g := g) dist v) : Role :=
  if useEarly C classify req then .early else .late

def terminalClone (C : Context g) {dist : Fin n → ℝ≥0} (classify : Classification g dist)
    {v : Fin n} (req : Outgoing (g := g) dist v) : Role :=
  if useEarly C classify req then .earlyClone else .lateClone

theorem terminalRole.active (C : Context g) {dist : Fin n → ℝ≥0} (classify : Classification g dist)
    {v : Fin n} (req : Outgoing (g := g) dist v) :
    NativeActivePropagation.ActiveHead (terminalRole C classify req) := by
  unfold terminalRole
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem direct_eligible (C : Context g) {dist : Fin n → ℝ≥0} (classify : Classification g dist)
    {v : Fin n} (req : Outgoing (g := g) dist v) (soft : ((cache g).get v).hard = false)
    (seen : Seen C ⟨v,terminalRole C classify req⟩)
    (read : seen.record.2.direct ⟨v,terminalRole C classify req⟩ = some (dist v)) :
    Eligible (Writer.direct seen read) req.head (weight es req.id) := by
  change (⟨terminalRole C classify req,.direct ⟨v,terminalRole C classify req⟩⟩ : NativeRoles.Source n) ∈ _
  cases choice : useEarly C classify req <;> simp only [terminalRole,choice,Bool.false_eq_true,ite_false,ite_true]
  · exact NativeRoles.exterior_late_direct_source (cache g) C.factor soft
  · have allowed := (Bool.and_eq_true_iff.mp choice).2
    simp [NativeRoles.externalSources,soft,allowed]
    exact .inr (.inr (.inl rfl))

private theorem terminal_eligible (C : Context g) {dist : Fin n → ℝ≥0} (classify : Classification g dist)
    {v : Fin n} (req : Outgoing (g := g) dist v) (soft : ((cache g).get v).hard = false)
    (writer : Writer C v (dist v))
    (sourceRole : writer.source = ⟨terminalClone C classify req,.terminal ⟨v,terminalRole C classify req⟩⟩) :
    Eligible writer req.head (weight es req.id) := by
  unfold Eligible
  rw [sourceRole]
  cases choice : useEarly C classify req <;>
    simp only [terminalRole,terminalClone,choice,Bool.false_eq_true,ite_false,ite_true]
  · exact NativeRoles.exterior_late_terminal_source (cache g) C.factor soft
  · exact NativeRoles.exterior_early_terminal_source (cache g) C.factor soft (Bool.and_eq_true_iff.mp choice).2

/-- A static exterior direct receiver plan. It names coverage and pays
the real clock and direct-data order of the chosen role. -/
structure DirectLayout (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    {j : Fin g.bodyCount} {v : Fin n} (cross : Crossing g dist j v) (writer : Writer C cross.tail (dist cross.tail))
    (role : Role) where
  bound : ℝ
  scalar : NativeActivePropagation.candidate g (dist cross.tail) (weight es cross.id) ⟨cross.head,role⟩ ≤ bound
  placement : ClockPlacement C writer.seen ⟨cross.head,role⟩ bound
  covers : CoversSite C ⟨cross.head,role⟩
  rawOrder : C.placed.root ⟨cross.head,role⟩ = C.placed.root ⟨cross.tail,writer.clock⟩ →
    writer.seen.record.1.key + barrier writer.seen.sample.reading.address
      (writer.seen.rootRun.job.location.address ⟨cross.head,role⟩) <
      (NativeRoles.baselines g dist metric).baseline (Address.index ⟨cross.head,role⟩).val

/-- Observe the actual first soft role from its original external
writer, with both its direct value and real clock. -/
theorem observe_entry (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    {j : Fin g.bodyCount} {v : Fin n} (cross : Crossing g dist j v) (writer : Writer C cross.tail (dist cross.tail))
    (eligible : Eligible writer cross.head (weight es cross.id)) {role : Role}
    (active : NativeActivePropagation.ActiveHead role) (layout : DirectLayout C metric cross writer role) :
    ∃ seen : Seen C ⟨cross.head,role⟩, seen.record.1.key ≤ layout.bound ∧
      seen.record.2.direct ⟨cross.head,role⟩ = some (dist cross.head) := by
  have best : IsDistance (graph es) s cross.head (dist cross.tail+weight es cross.id) :=
    (Crossing.tight cross).symm ▸ metric cross.head
  obtain ⟨seen,key,raw⟩ := NativeActivePropagation.observe_exterior_direct C writer cross.id (Crossing.original cross)
    (Crossing.boundary cross) (body_site owners cross.inside).1 eligible active layout.bound
    layout.scalar layout.placement layout.covers best dist metric calibration layout.rawOrder
  exact ⟨seen,key,(Crossing.tight cross) ▸ raw⟩

/-- A zero-cost high suffix reads its exterior direct E/H instead of
requesting an interior terminal clone. -/
theorem zero_direct (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) (classify : Classification g dist)
    {j : Fin g.bodyCount} {v : Fin n} (owner : g.owner.get v = some j)
    (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v) (zero : cross.rest = 0)
    (writer : Writer C cross.tail (dist cross.tail)) (eligible : Eligible writer cross.head (weight es cross.id))
    (layout : DirectLayout C metric cross writer (terminalRole C classify req)) :
    ∃ result : Writer C v (dist v), Eligible result req.head (weight es req.id) ∧ result.seen.record.1.key ≤ layout.bound := by
  have same : cross.head = v := zero_end positive cross.suffix zero
  obtain ⟨seen,key,raw⟩ := observe_entry C metric calibration owners cross writer eligible (terminalRole.active C classify req) layout
  let role := terminalRole C classify req
  let evidence (q : Fin n) := ∃ seen : Seen C ⟨q,role⟩,
    seen.record.2.direct ⟨q,role⟩ = some (dist q) ∧ seen.record.1.key ≤ layout.bound
  have result : evidence v := Eq.mp (congrArg evidence same) ⟨seen,raw,key⟩
  obtain ⟨terminal,price,upper⟩ := result
  exact ⟨Writer.direct terminal price,direct_eligible C classify req (body_site owners owner).1 terminal price,upper⟩

/-- Geometric placement for the finite raw legs selected within the
suffix. The raw program and entry write are built from the same native
crossing used by the potential induction. -/
structure RawLayout (C : Context g) {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    (cross : Crossing g dist j v) (writer : Writer C cross.tail (dist cross.tail)) where
  chosen : List (NativeSelectedLegs.RawLeg (Address n))
  valid : ∀ x w y, (x,w,y) ∈ chosen → NativeBodyPaths.Leg g j x w y
  release : NativeEntryRelease.EntryPlacement C writer.seen cross.head (dist cross.head)
  nonnegative : ∀ job ∈ C.jobs, Nonnegative job.tree
  inequalities : ∀ job ∈ C.jobs, ∀ x w y, (x,w,y) ∈ chosen →
    let loc := job.location
    loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
      (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
        loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
          (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site))

def RawLayout.program {C : Context g} {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    {cross : Crossing g dist j v} {writer : Writer C cross.tail (dist cross.tail)}
    (layout : RawLayout C cross writer) (metric : Metric (s := s) (es := es) dist) (owners : Owners g) :
    NativePassiveReceipts.Program C.rows s :=
  NativeSelectedLegs.restrict (NativePassiveReceipts.bodyProgram C (body_site owners cross.inside) dist metric)
    layout.chosen layout.valid

theorem RawLayout.paid {C : Context g} {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount} {v : Fin n}
    {cross : Crossing g dist j v} {writer : Writer C cross.tail (dist cross.tail)}
    (layout : RawLayout C cross writer) (metric : Metric (s := s) (es := es) dist) (owners : Owners g)
    (eligible : Eligible writer cross.head (weight es cross.id)) :
    ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, (layout.program metric owners).Paid r.job.location o := by
  have seed := NativeEntryRelease.registered_entry C writer cross.id (Crossing.original cross) (Crossing.boundary cross)
    (body_site owners cross.inside).1 eligible
  rw [Crossing.tight cross] at seed
  exact NativeSelectedLegs.paid C writer.seen (body_site owners cross.inside) dist metric
    layout.chosen layout.valid seed layout.release layout.nonnegative layout.inequalities

/-- The independent hard-host wake has its own scalar coverage and
placement. The clock relies on an actual earlier hard witness. -/
abbrev HardBound (C : Context g) (dist : Fin n → ℝ≥0) :=
  ∀ v, HardRead C dist v → Prop

abbrev Prior (C : Context g) (dist : Fin n → ℝ≥0) (known : HardBound C dist) (v : Fin n) :=
  ∀ q, g.owner.get q = none → height g dist q < height g dist v →
    ∃ host : HardRead C dist q, known q host

structure LowClock (C : Context g) (dist : Fin n → ℝ≥0) (known : HardBound C dist) (v : Fin n) where
  bound : ℝ
  scalar : NativeLowActivation.wakePrice g (dist (Host g v)) v ≤ bound
  placement : ∀ host : HardRead C dist (Host g v), known (Host g v) host → ClockPlacement C host.seen (late v) bound
  covers : CoversSite C (late v)

private theorem stage_soft (owners : Owners g) {j : Fin g.bodyCount} {v : Fin n}
    (owner : g.owner.get v = some j) : g.stage.hard.get v = false := by
  simpa only [NativeRoles.table_read] using (body_site owners owner).1

theorem observe_low (C : Context g) {dist : Fin n → ℝ≥0} (owners : Owners g)
    {j : Fin g.bodyCount} {v : Fin n} (owner : g.owner.get v = some j)
    {known : HardBound C dist} (host : HardRead C dist (Host g v)) (hostKey : known (Host g v) host)
    (clock : LowClock C dist known v) :
    ∃ seen : Seen C (late v), seen.record.1.key ≤ clock.bound :=
  NativeLowActivation.observe_low C host.seen _ host.raw (stage_soft owners owner) rfl
    clock.bound clock.scalar (clock.placement host hostKey) clock.covers

/-- The exterior raw donor must precede a direct receiver even when a
different hard-host row supplies that receiver's low H clock. -/
inductive RawOrder (C : Context g) {a : Address n} (writer : Seen C a) (target : Address n) (baseline : ℝ) : Prop
  | later (before : C.placed.root a < C.placed.root target)
  | shared (same : C.placed.root target = C.placed.root a)
      (nonnegative : Nonnegative writer.rootRun.job.tree)
      (allocated : ∀ site, writer.rootRun.job.location.handle site = some target →
        writer.rootRun.job.location.address target = site)
      (strict : writer.record.1.key + barrier writer.sample.reading.address
        (writer.rootRun.job.location.address target) < baseline)

private theorem typed_handle {C : Context g} {a : Address n} (seen : Seen C a)
    (r : NativeRootForest.Executed (Address n) (Address n)) (same : seen.rootRun = r) :
    r.job.location.handle (NativeSeenPrices.inJob seen r same).reading.address = some a := by
  cases same
  exact seen.logged.assigned.trans (congrArg some seen.handle)

theorem RawOrder.serial {C : Context g} {a target : Address n} (writer : Seen C a) (read : Seen C target)
    (dist : Fin n → ℝ≥0) (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric)
    (order : RawOrder C writer target ((NativeRoles.baselines g dist metric).baseline target.index.val)) :
    writer.record.1.serial < read.record.1.serial := by
  cases order with
  | later before =>
    exact NativeRootReceipts.cross_serial C.rows C.seeds C.jobs C.ordered (NativeSelectedPaths.initial (s := s))
      writer.opened read.opened (by rwa [writer.home,read.home]) writer.firing read.firing
  | shared same nonnegative allocated paid =>
    apply NativeSeenPrices.writer_precedes C dist metric calibration writer read same nonnegative
    rw [← allocated _ (typed_handle read writer.rootRun (NativeSeenPrices.shared_job writer read same))]
    exact paid

/-- At a low entry with no interior edge, the real hard host wakes H,
while the actual exterior writer supplies H's separate direct price. -/
theorem zero_low (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) (classify : Classification g dist)
    {known : HardBound C dist} {j : Fin g.bodyCount} {v : Fin n} (owner : g.owner.get v = some j) (low : classify.low v = true)
    (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v) (zero : cross.rest = 0)
    (prior : Prior C dist known v)
    (writer : Writer C cross.tail (dist cross.tail)) (eligible : Eligible writer cross.head (weight es cross.id))
    (clock : LowClock C dist known v)
    (order : RawOrder C writer.seen (late v) ((NativeRoles.baselines g dist metric).baseline (late v).index.val)) :
    ∃ result : Writer C v (dist v), Eligible result req.head (weight es req.id) ∧ result.seen.record.1.key ≤ clock.bound := by
  have body := body_site owners owner
  have atHead : cross.head = v := zero_end positive cross.suffix zero
  obtain ⟨host,hostKey⟩ := low_host dist classify owners positive body low le_rfl prior
  obtain ⟨seen,upper⟩ := observe_low C owners owner host hostKey clock
  have actualEdge := Eq.mp (congrArg (Incident (graph es) cross.id cross.tail (weight es cross.id)) atHead)
    (Crossing.original cross)
  have tight := (Crossing.tight cross).trans (congrArg dist atHead)
  have boundary := Eq.mp (congrArg (NativeRoles.Boundary (cache g) cross.tail) atHead) (Crossing.boundary cross)
  have exterior := Eq.mp (congrArg (fun q => Eligible writer q (weight es cross.id)) atHead) eligible
  have serial := RawOrder.serial writer.seen seen dist metric calibration order
  have direct := NativeExteriorWriters.soft_direct_after C writer cross.id actualEdge
    boundary body.1 exterior seen serial (tight.symm ▸ metric v)
  rw [tight] at direct
  exact ⟨Writer.direct seen direct,Writer.late_eligible seen direct body.1,upper⟩

/-- The positive low endpoint has a protected terminal clone selected
from its real original suffix. Its earlier hard host provides the clock
and its own paid clone provides the exact value. -/
theorem positive_low (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) (classify : Classification g dist)
    {known : HardBound C dist} {j : Fin g.bodyCount} {v : Fin n} (owner : g.owner.get v = some j) (low : classify.low v = true)
    (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v)
    (prior : Prior C dist known v)
    (writer : Writer C cross.tail (dist cross.tail)) (eligible : Eligible writer cross.head (weight es cross.id))
    (clock : LowClock C dist known v) (layout : RawLayout C cross writer)
    (path : RawRetirement.Protected (layout.program metric owners).seed (layout.program metric owners).leg ⟨v,.lateClone⟩)
    (due : ∀ seen : Seen C (late v), let loc := seen.rootRun.job.location
      let q : Address n := ⟨v,.lateClone⟩
      loc.ports.ticketRoot q < loc.ports.root ∨
        (loc.ports.ticketRoot q = loc.ports.root ∧
          loc.ports.adjust q (dist v) + barrier (loc.address (loc.ports.ticket q)) seen.sample.reading.address ≤
            (NativeRoles.baselines g dist metric).baseline (late v).index.val)) :
    ∃ result : Writer C v (dist v), Eligible result req.head (weight es req.id) ∧ result.seen.record.1.key ≤ clock.bound := by
  have body := body_site owners owner
  obtain ⟨host,hostKey⟩ := low_host dist classify owners positive body low le_rfl prior
  obtain ⟨mature,_,matching,upper⟩ := NativeLowActivation.mature_low C host.seen dist metric calibration host.raw
    (stage_soft owners owner) rfl clock.bound clock.scalar (clock.placement host hostKey) clock.covers
    (layout.program metric owners) (layout.paid metric owners eligible) path due
  refine ⟨mature,?_,upper⟩
  ·
    unfold Eligible
    rw [matching]
    exact NativeRoles.exterior_late_terminal_source (cache g) C.factor body.1

open NativePassiveReceipts (Program)
open NativeReadyActivation (J receipt Served ReadySend SameContainer)
open RawRetirement (Protected)

abbrev Paid {C : Context g} (program : Program C.rows s) : Prop :=
  ∀ r ∈ C.run.opened, ∀ o ∈ r.samples, program.Paid r.job.location o

/-- A passive ticket falls below the receiver's static baseline at its
typed position, or has a strictly earlier root. -/
def RawDeadline (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) (head ticket : Address n) : Prop :=
  ∀ seen : Seen C head, let loc := seen.rootRun.job.location
    loc.ports.ticketRoot ticket < loc.ports.root ∨
      (loc.ports.ticketRoot ticket = loc.ports.root ∧
        loc.ports.adjust ticket (program.truth ticket) +
          barrier (loc.address (loc.ports.ticket ticket)) seen.sample.reading.address ≤
        (NativeRoles.baselines g dist metric).baseline head.index.val)

/-- At the last low site the ordinary H donor either uses the exterior
direct value or its separately registered and protected H terminal clone. -/
inductive LowPayload (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    {j : Fin g.bodyCount} {v : Fin n} (cross : Crossing g dist j v)
    (writer : Writer C cross.tail (dist cross.tail)) (program : Program C.rows s) (x : Fin n) : Prop
  | exterior (head : cross.head = x)
      (order : RawOrder C writer.seen (late x) ((NativeRoles.baselines g dist metric).baseline (late x).index.val))
  | terminal (chosen : Protected program.seed program.leg ⟨x,.lateClone⟩)
      (due : RawDeadline C metric program (late x) ⟨x,.lateClone⟩)

theorem LowPayload.realize {C : Context g} {dist : Fin n → ℝ≥0} {metric : Metric (s := s) (es := es) dist}
    {j : Fin g.bodyCount} {v x : Fin n} {cross : Crossing g dist j v}
    {outer : Writer C cross.tail (dist cross.tail)} {program : Program C.rows s}
    (payload : LowPayload C metric cross outer program x) (calibration : NativeSeenPrices.Calibrated C dist metric)
    (owners : Owners g) (owner : g.owner.get x = some j) {known : HardBound C dist}
    (host : HardRead C dist (Host g x)) (hostKey : known (Host g x) host)
    (clock : LowClock C dist known x) (external : Eligible outer cross.head (weight es cross.id))
    (paid : Paid program) :
    ∃ writer : Writer C x (dist x), NativeActivePropagation.ActiveDonor x writer.source ∧
      writer.seen.record.1.key ≤ clock.bound := by
  cases payload with
  | exterior atHead order =>
    obtain ⟨seen,upper⟩ := observe_low C owners owner host hostKey clock
    have edge := Eq.mp (congrArg (Incident (graph es) cross.id cross.tail (weight es cross.id)) atHead)
      (Crossing.original cross)
    have tight := (Crossing.tight cross).trans (congrArg dist atHead)
    have boundary := Eq.mp (congrArg (NativeRoles.Boundary (cache g) cross.tail) atHead) (Crossing.boundary cross)
    have eligible := Eq.mp (congrArg (fun q => Eligible outer q (weight es cross.id)) atHead) external
    have serial := RawOrder.serial outer.seen seen dist metric calibration order
    have direct := NativeExteriorWriters.soft_direct_after C outer cross.id edge
      boundary (body_site owners owner).1 eligible seen serial (tight.symm ▸ metric x)
    rw [tight] at direct
    exact ⟨Writer.direct seen direct,.inr (.inl rfl),upper⟩
  | terminal chosen due =>
    obtain ⟨writer,_,matching,upper⟩ := NativeLowActivation.mature_low C host.seen dist metric calibration host.raw
      (stage_soft owners owner) rfl clock.bound clock.scalar (clock.placement host hostKey) clock.covers program paid chosen due
    exact ⟨writer,.inr (.inr matching),upper⟩

/-- An ordinary paid send names an original tight numbered edge in
the selected soft body. -/
structure ActiveSend (C : Context g) (dist : Fin n → ℝ≥0) (j : Fin g.bodyCount)
    {x : Fin n} (writer : Writer C x (dist x)) (target : Address n) (limit : ℝ) where
  id : Fin m
  tail : BodySite g j x
  head : BodySite g j target.site
  edge : Incident (graph es) id x (weight es id) target.site
  tight : dist x + weight es id = dist target.site
  scalar : NativeActivePropagation.candidate g (dist x) (weight es id) target ≤ limit
  clock : ClockPlacement C writer.seen target limit
  cover : CoversSite C target

/-- The first high receipt is reached by a real ordinary send or is
admitted at the already observed first sentinel. -/
inductive Start (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (limit : Fin n → ℝ) (program : Program C.rows s) (j : Fin g.bodyCount)
    {x : Fin n} (writer : Writer C x (dist x)) : Fin n → Prop
  | send {y} (step : ActiveSend C dist j writer (J y) (limit y))
      (chosen : Protected program.seed program.leg (receipt y))
      (due : RawDeadline C metric program (J y) (receipt y)) : Start C metric limit program j writer y
  | reuse {y} (clock : writer.clock = .sentinel)
      (scope : SameContainer C x y) (key : writer.seen.record.1.key ≤ limit y)
      (chosen : Protected program.seed program.leg (receipt y))
      (due : RawDeadline C metric program (J x) (receipt y)) : Start C metric limit program j writer y

theorem Start.realize {C : Context g} {dist : Fin n → ℝ≥0} {metric : Metric (s := s) (es := es) dist}
    {limit : Fin n → ℝ} {program : Program C.rows s} {j : Fin g.bodyCount} {x y : Fin n}
    {writer : Writer C x (dist x)} (start : Start C metric limit program j writer y)
    (usable : NativeActivePropagation.ActiveDonor x writer.source)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (paid : Paid program) :
    Nonempty (Served C dist limit y) := by
  cases start with
  | send step chosen due =>
    exact NativeReadyActivation.start_active C writer usable step.tail step.head step.id step.edge
      dist metric limit step.scalar step.clock step.cover calibration program paid chosen due
  | reuse clock scope key chosen due =>
    obtain ⟨role,seen,_,_⟩ := writer
    change role = .sentinel at clock
    subst role
    have raw := NativeActivePropagation.read_paid_ticket C seen dist metric calibration program paid
      (receipt y) chosen (due seen)
    exact NativeReadyActivation.start_ready C seen dist metric limit scope key program paid chosen ⟨dist y,raw⟩

/-- Geometry for one registered ready row. Same-container service is
chosen by inspecting the real bank, then applying the catch-up
inequality if the selected receipt has not yet retired. -/
inductive ReadyMove {C : Context g} {dist : Fin n → ℝ≥0} {metric : Metric (s := s) (es := es) dist}
    {limit : Fin n → ℝ} {program : Program C.rows s} {x y : Fin n}
    (send : ReadySend C dist x (J y)) (current : Served C dist limit x) : Prop
  | forward (position : ClockPlacement C current.event (J y) (limit y))
  | same (home : current.event.rootRun.job.location.ports.ticketRoot (receipt y) ≤ current.event.rootRun.job.id)
      (scope : SameContainer C current.observer y) (different : current.observer ≠ y)
      (advance : limit x ≤ limit y) (nonnegative : Nonnegative current.event.rootRun.job.tree)
      (allocated : ∀ site, current.event.rootRun.job.location.handle site = some (J y) →
        current.event.rootRun.job.location.address (J y) = site)
      (bound : let loc := current.event.rootRun.job.location
        loc.ports.adjust (receipt y) (program.truth (receipt y)) +
          barrier (loc.address (loc.ports.ticket (receipt y))) current.event.sample.reading.address +
          barrier current.event.sample.reading.address (loc.address (J y)) ≤ limit y)

/-- Typed registration and position for ready dispatch. These concern
the sender supplied by the preceding proof step. -/
structure ReadyDispatch {C : Context g} {dist : Fin n → ℝ≥0} {limit : Fin n → ℝ}
    {x : Fin n} {target : Address n} (send : ReadySend C dist x target)
    (current : Served C dist limit x) : Prop where
  matching : ReadyItems.Matching send.item current.event.record.1
  handles : ∀ sample ∈ current.event.rootRun.samples, current.event.rootRun.job.id = C.placed.root sample.handle

structure ReadyHop (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (limit : Fin n → ℝ) (program : Program C.rows s) (x y : Fin n) where
  send : ReadySend C dist x (J y)
  chosen : Protected program.seed program.leg (receipt y)
  scalar : send.price ≤ limit y
  cover : CoversSite C (J y)
  due : RawDeadline C metric program (J y) (receipt y)
  dispatch : ∀ current : Served C dist limit x, ReadyDispatch send current
  movement : ∀ current : Served C dist limit x, ReadyMove (metric := metric) (program := program) send current

theorem ReadyHop.realize {C : Context g} {dist : Fin n → ℝ≥0} {metric : Metric (s := s) (es := es) dist}
    {limit : Fin n → ℝ} {program : Program C.rows s} {x y : Fin n} (hop : ReadyHop C metric limit program x y)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (paid : Paid program)
    (current : Served C dist limit x) : Nonempty (Served C dist limit y) := by
  let item : NativeReadyActivation.Step C dist metric limit program x y := ⟨hop.send,hop.chosen,by
    intro active
    have dispatch := hop.dispatch active
    cases hop.movement active with
    | forward placement =>
      exact .transmit dispatch.matching placement dispatch.handles hop.scalar hop.cover hop.due
    | same home scope different advance nonnegative allocated bound =>
      exact NativeHighCatchup.same_container_step C active program paid hop.chosen home scope different advance
        nonnegative allocated bound hop.send dispatch.matching dispatch.handles hop.scalar hop.cover hop.due⟩
  exact item.realize calibration paid current

/-- The registered finite sentinel sequence from the chosen start to
the last sentinel before E or H. -/
inductive ReadyChain (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (limit : Fin n → ℝ) (program : Program C.rows s) : Fin n → Fin n → Prop
  | empty (v : Fin n) : ReadyChain C metric limit program v v
  | snoc {x y z : Fin n} : ReadyChain C metric limit program x y →
      ReadyHop C metric limit program y z → ReadyChain C metric limit program x z

theorem ReadyChain.realize {C : Context g} {dist : Fin n → ℝ≥0} {metric : Metric (s := s) (es := es) dist}
    {limit : Fin n → ℝ} {program : Program C.rows s} {x y : Fin n} (chain : ReadyChain C metric limit program x y)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (paid : Paid program)
    (current : Served C dist limit x) : Nonempty (Served C dist limit y) := by
  induction chain with
  | empty => exact ⟨current⟩
  | snoc _ hop ih =>
    obtain ⟨next⟩ := ih
    exact hop.realize calibration paid next

/-- A positive high suffix ends at the requested E or H. The last
edge is either the immediate ordinary registered send, or a ready
send after a finite sentinel sequence. Its exact terminal clone has
an independent protected raw program. -/
inductive HighEpisode (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (program : Program C.rows s) (j : Fin g.bodyCount) {x v : Fin n}
    (writer : Writer C x (dist x)) (role clone : Role) (bound : ℝ) : Prop
  | direct (step : ActiveSend C dist j writer ⟨v,role⟩ bound)
      (chosen : Protected program.seed program.leg ⟨v,clone⟩)
      (due : RawDeadline C metric program ⟨v,role⟩ ⟨v,clone⟩) :
      HighEpisode C metric program j (v := v) writer role clone bound
  | ready (limit : Fin n → ℝ) (first last : Fin n)
      (start : Start C metric limit program j writer first)
      (chain : ReadyChain C metric limit program first last)
      (step : ReadySend C dist last ⟨v,role⟩) (price : step.price ≤ bound)
      (dispatch : ∀ current : Served C dist limit last, ReadyDispatch step current)
      (place : ∀ current : Served C dist limit last, ClockPlacement C current.event ⟨v,role⟩ bound)
      (cover : CoversSite C ⟨v,role⟩) (chosen : Protected program.seed program.leg ⟨v,clone⟩)
      (due : RawDeadline C metric program ⟨v,role⟩ ⟨v,clone⟩) :
      HighEpisode C metric program j (v := v) writer role clone bound

theorem HighEpisode.realize {C : Context g} {dist : Fin n → ℝ≥0} {metric : Metric (s := s) (es := es) dist}
    {program : Program C.rows s} {j : Fin g.bodyCount} {x v : Fin n} {writer : Writer C x (dist x)}
    {role clone : Role} {bound : ℝ} (episode : HighEpisode C metric program j (v := v) writer role clone bound)
    (usable : NativeActivePropagation.ActiveDonor x writer.source) (target : NativeActivePropagation.ActiveHead role)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (paid : Paid program) :
    ∃ result : Writer C v (dist v), result.source = ⟨clone,.terminal ⟨v,role⟩⟩ ∧ result.seen.record.1.key ≤ bound := by
  cases episode with
  | direct step chosen due =>
    obtain ⟨seen,upper,raw⟩ := NativeActivePropagation.observe_active_paid C writer usable step.tail step.head
      step.id step.edge target bound step.scalar step.clock step.cover dist metric calibration program paid ⟨v,clone⟩ chosen due
    exact ⟨Writer.terminal seen clone raw,rfl,upper⟩
  | ready limit first last start chain step price dispatch place cover chosen due =>
    obtain ⟨initial⟩ := start.realize usable calibration paid
    obtain ⟨current⟩ := chain.realize calibration paid initial
    have registered := dispatch current
    obtain ⟨result,_,source,upper⟩ := step.mature_terminal current calibration paid bound price registered.matching
      (place current) registered.handles cover chosen due
    exact ⟨result,source,upper⟩

/-- The soft body's local obligations can be discharged by providing
typed protection and clock placement for the applicable shortest-suffix
case. Earlier hard observations are obtained by the potential induction. -/
abbrev EntryCheck (C : Context g) (dist : Fin n → ℝ≥0) :=
  ∀ {v j} (cross : Crossing g dist j v), Writer C cross.tail (dist cross.tail) → Prop

structure Placement (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (owners : Owners g) (classify : Classification g dist)
    (cap : ∀ {v}, Outgoing (g := g) dist v → ℝ) (known : HardBound C dist) (paidEntry : EntryCheck C dist) : Prop where
  zeroHigh : ∀ {v j} (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v),
    cross.rest = 0 → classify.low v = false →
    ∀ writer : Writer C cross.tail (dist cross.tail), Eligible writer cross.head (weight es cross.id) → paidEntry cross writer →
    ∃ direct : DirectLayout C metric cross writer (terminalRole C classify req), direct.bound ≤ cap req
  zeroLow : ∀ {v j} (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v),
    cross.rest = 0 → classify.low v = true →
    ∀ writer : Writer C cross.tail (dist cross.tail), Eligible writer cross.head (weight es cross.id) → paidEntry cross writer →
    ∃ clock : LowClock C dist known v, clock.bound ≤ cap req ∧
      RawOrder C writer.seen (late v) ((NativeRoles.baselines g dist metric).baseline (late v).index.val)
  terminalLow : ∀ {v j} (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v),
    0 < cross.rest → classify.low v = true →
    ∀ writer : Writer C cross.tail (dist cross.tail), Eligible writer cross.head (weight es cross.id) → paidEntry cross writer →
    ∃ clock : LowClock C dist known v, ∃ raw : RawLayout C cross writer, clock.bound ≤ cap req ∧
      Protected (raw.program metric owners).seed (raw.program metric owners).leg ⟨v,.lateClone⟩ ∧
      RawDeadline C metric (raw.program metric owners) (late v) ⟨v,.lateClone⟩
  highEntry : ∀ {v j} (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v),
    0 < cross.rest → classify.low cross.head = false → HighRun g classify.low j cross.head v cross.rest →
    ∀ writer : Writer C cross.tail (dist cross.tail), Eligible writer cross.head (weight es cross.id) → paidEntry cross writer →
    ∃ clock : DirectLayout C metric cross writer .sentinel, ∃ raw : RawLayout C cross writer,
      ∀ starter : Writer C cross.head (dist cross.head),
        starter.source = ⟨.sentinel,.direct (J cross.head)⟩ → starter.seen.record.1.key ≤ clock.bound →
        HighEpisode C metric (raw.program metric owners) j (v := v) starter
          (terminalRole C classify req) (terminalClone C classify req) (cap req)
  highAfterLow : ∀ {v j x a b} (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v),
    BodySite g j x → classify.low x = true → BodyWalk g j cross.head x a → HighRun g classify.low j x v b →
    a+b = cross.rest → 0 < b →
    ∀ writer : Writer C cross.tail (dist cross.tail), Eligible writer cross.head (weight es cross.id) → paidEntry cross writer →
    ∃ clock : LowClock C dist known x, ∃ raw : RawLayout C cross writer,
      LowPayload C metric cross writer (raw.program metric owners) x ∧
      ∀ starter : Writer C x (dist x), NativeActivePropagation.ActiveDonor x starter.source →
        starter.seen.record.1.key ≤ clock.bound →
        HighEpisode C metric (raw.program metric owners) j (v := v) starter
          (terminalRole C classify req) (terminalClone C classify req) (cap req)

private theorem RawDeadline.exact_price {C : Context g} {dist : Fin n → ℝ≥0}
    {metric : Metric (s := s) (es := es) dist} {program : Program C.rows s} {head ticket : Address n}
    (due : RawDeadline C metric program head ticket) (seen : Seen C head) :
    let loc := seen.rootRun.job.location
    loc.ports.ticketRoot ticket < loc.ports.root ∨
      (loc.ports.ticketRoot ticket = loc.ports.root ∧
        loc.ports.adjust ticket (dist ticket.site) +
          barrier (loc.address (loc.ports.ticket ticket)) seen.sample.reading.address ≤
        (NativeRoles.baselines g dist metric).baseline head.index.val) := by
  have exactPrice : program.truth ticket = dist ticket.site :=
    le_antisymm ((program.metric ticket).2 _ (metric ticket.site).1) ((metric ticket.site).2 _ (program.metric ticket).1)
  simpa only [exactPrice] using due seen

/-- Realize the selected outgoing demand with the actual eligible
writer and its real event key. The maximal low point is determined by
the original suffix, and its hard host strictly precedes this demand. -/
theorem softStep_timed (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) (classify : Classification g dist)
    (cap : ∀ {v}, Outgoing (g := g) dist v → ℝ) {known : HardBound C dist} {paidEntry : EntryCheck C dist}
    (placement : Placement C metric owners classify cap known paidEntry)
    {v : Fin n} {j : Fin g.bodyCount} (owner : g.owner.get v = some j)
    (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v)
    (prior : Prior C dist known v)
    (writer : Writer C cross.tail (dist cross.tail)) (eligible : Eligible writer cross.head (weight es cross.id))
    (entryKey : paidEntry cross writer) :
    ∃ result : Writer C v (dist v), Eligible result req.head (weight es req.id) ∧ result.seen.record.1.key ≤ cap req := by
  by_cases zero : cross.rest = 0
  · cases site : classify.low v with
    | false =>
      obtain ⟨direct,upper⟩ := placement.zeroHigh req cross zero site writer eligible entryKey
      obtain ⟨result,available,key⟩ := zero_direct C metric calibration owners positive classify
        owner req cross zero writer eligible direct
      exact ⟨result,available,key.trans upper⟩
    | true =>
      obtain ⟨clock,upper,order⟩ := placement.zeroLow req cross zero site writer eligible entryKey
      obtain ⟨result,available,key⟩ := zero_low C metric calibration owners positive classify
        owner site req cross zero prior writer eligible clock order
      exact ⟨result,available,key.trans upper⟩
  have positiveRest : 0 < cross.rest := pos_iff_ne_zero.mpr zero
  cases split_last_low classify.low (body_site owners cross.inside) (Crossing.interior cross owners) with
  | high firstHigh path =>
    obtain ⟨clock,raw,episode⟩ := placement.highEntry req cross positiveRest firstHigh path writer eligible entryKey
    obtain ⟨seen,key,direct⟩ := observe_entry C metric calibration owners cross writer eligible (.inl rfl) clock
    let starter := Writer.direct seen direct
    obtain ⟨result,source,upper⟩ := (episode starter rfl key).realize (.inl rfl) (terminalRole.active C classify req)
      calibration (raw.paid metric owners eligible)
    exact ⟨result,terminal_eligible C classify req (body_site owners owner).1 result source,upper⟩
  | lastLow x a b inside lowX before after total =>
    by_cases noLater : b = 0
    · have same := zero_end positive after noLater
      have lowV := (congrArg classify.low same).symm.trans lowX
      obtain ⟨clock,raw,upper,path,due⟩ := placement.terminalLow req cross positiveRest lowV writer eligible entryKey
      obtain ⟨result,available,key⟩ := positive_low C metric calibration owners positive classify
        owner lowV req cross prior writer eligible clock raw path (fun seen => RawDeadline.exact_price due seen)
      exact ⟨result,available,key.trans upper⟩
    · have later : 0 < b := pos_iff_ne_zero.mpr noLater
      obtain ⟨clock,raw,launch,episode⟩ := placement.highAfterLow req cross inside lowX before after total later writer eligible entryKey
      obtain ⟨host,hostKey⟩ := last_low_host dist metric classify owners positive cross inside lowX before after total prior
      have insideX : g.owner.get x = some j := by
        have h := inside.2
        rw [NativeRoles.table_read] at h
        exact h
      have paid := raw.paid metric owners eligible
      obtain ⟨starter,usable,key⟩ := launch.realize calibration owners insideX host hostKey clock eligible paid
      obtain ⟨result,source,upper⟩ := (episode starter usable key).realize usable (terminalRole.active C classify req)
        calibration paid
      exact ⟨result,terminal_eligible C classify req (body_site owners owner).1 result source,upper⟩

/-- Ordinary local demand induction follows from the typed hard and
soft placements. The timed soft theorem preserves the stronger bound
for any later strict cross-root or same-root demand. -/
theorem localSteps (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) (classify : Classification g dist)
    (cap : ∀ {v}, Outgoing (g := g) dist v → ℝ) (hardLayout : NativeDemandInduction.HardPlacement C dist)
    (softLayout : Placement C metric owners classify cap (fun _ _ => True) (fun _ _ => True)) : NativeDemandInduction.Local C dist where
  hardStep := NativeDemandInduction.hardStep_of_placement C dist metric calibration hardLayout
  softStep {v} {_} owner req cross prior writer eligible := by
    have earlier : Prior C dist (fun _ _ => True) v := by
      intro q hardQ below
      obtain ⟨read⟩ := prior q hardQ below
      exact ⟨read,trivial⟩
    obtain ⟨result,valid,_⟩ := softStep_timed C metric calibration owners positive classify cap softLayout
      owner req cross earlier writer eligible trivial
    exact ⟨result,valid⟩

/-- A rated past hard witness has the physical hard station key. -/
def HardKey (C : Context g) (dist : Fin n → ℝ≥0) : HardBound C dist :=
  fun v read => read.seen.record.1.key = (dist v : ℝ)

/-- The entering writer carries the outgoing deadline attached to this
specific original edge and orientation. -/
def EntryKey (C : Context g) (dist : Fin n → ℝ≥0) (cap : NativeDemandPrices.Deadline (g := g) dist) :
    EntryCheck C dist :=
  fun cross writer => ∀ req : Outgoing (g := g) dist cross.tail,
    req.head = cross.head → req.id = cross.id → writer.seen.record.1.key ≤ cap req

private theorem same_request {dist : Fin n → ℝ≥0} {v : Fin n} (x y : Outgoing (g := g) dist v)
    (heads : x.head = y.head) (ids : x.id = y.id) : x = y := by
  cases x
  cases y
  cases heads
  cases ids
  rfl

private theorem owner_end {j : Fin g.bodyCount} {x y : Fin n} {w : ℝ≥0}
    (suffix : Walk (graph es) (fun a _ b => g.owner.get a = some j ∧ g.owner.get b = some j) x y w)
    (owner : g.owner.get x = some j) : g.owner.get y = some j := by
  cases suffix with
  | nil => exact owner
  | snoc _ _ inside => exact inside.2

/-- The rated induction provides exactly the prior keys used by the
arithmetic obligations. The result is an actual eligible writer at
the new demand's own deadline. -/
theorem ratedSoftStep (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) (classify : Classification g dist)
    (cap : NativeDemandPrices.Deadline (g := g) dist)
    (placement : Placement C metric owners classify cap (HardKey C dist) (EntryKey C dist cap))
    {v : Fin n} {j : Fin g.bodyCount} (req : Outgoing (g := g) dist v) (cross : Crossing g dist j v)
    (incoming : Outgoing (g := g) dist cross.tail) (head : incoming.head = cross.head) (id : incoming.id = cross.id)
    (prior : ∀ q, g.owner.get q = none → height g dist q < height g dist v →
      Nonempty (NativeDemandPrices.TimedHardRead C dist q))
    (sent : NativeDemandPrices.TimedWriter C dist incoming (cap incoming)) :
    Nonempty (NativeDemandPrices.TimedWriter C dist req (cap req)) := by
  have earlier : Prior C dist (HardKey C dist) v := by
    intro q hardQ below
    obtain ⟨read⟩ := prior q hardQ below
    exact ⟨read.toHardRead,read.key⟩
  have allowed : Eligible sent.writer cross.head (weight es cross.id) := by
    simpa only [head,id] using sent.permitted
  have incomingKey : EntryKey C dist cap cross sent.writer := by
    intro other sameHead sameId
    have equal := same_request other incoming (sameHead.trans head.symm) (sameId.trans id.symm)
    rw [equal]
    exact sent.key
  obtain ⟨writer,authorized,key⟩ := softStep_timed C metric calibration owners positive classify cap placement
    (owner_end cross.suffix cross.inside) req cross earlier sent.writer allowed incomingKey
  exact ⟨⟨writer,authorized,key⟩⟩

/-- Combine the independently placed hard clocks with the actual
rated soft-suffix realization. -/
theorem ratedSteps (C : Context g) {dist : Fin n → ℝ≥0} (metric : Metric (s := s) (es := es) dist)
    (calibration : NativeSeenPrices.Calibrated C dist metric) (owners : Owners g)
    (positive : ∀ i, 0 < (es i).cost) (classify : Classification g dist)
    (cap : NativeDemandPrices.Deadline (g := g) dist)
    (hardLimit : ∀ {v : Fin n} (req : Outgoing (g := g) dist v), ((cache g).get v).hard = true →
      (dist v : ℝ) ≤ cap req)
    (hardStep : ∀ {v : Fin n} (req : Outgoing (g := g) dist v), ((cache g).get req.head).hard = true →
      NativeDemandPrices.TimedWriter C dist req (cap req) →
      Nonempty (NativeDemandPrices.TimedHardRead C dist req.head))
    (soft : Placement C metric owners classify cap (HardKey C dist) (EntryKey C dist cap)) :
    NativeDemandPrices.Local C dist cap where
  hardLimit := hardLimit
  hardStep := hardStep
  softStep := ratedSoftStep C metric calibration owners positive classify cap soft

end UndirectedSSSP.NativeSoftDemand
