import NativeBasePassiveGeometry
import NativeCopiedProxyTimes
import NativeReadyRegistration

/-! High passive receipts at real sentinel and early clocks, and the
ready scalar of a genuine tight interior edge. The ordinary geometry
shares each passive pointer with its corresponding active base, while
keeping their physical cells separately addressed. -/

noncomputable section
namespace UndirectedSSSP.NativeBaseHigh

open scoped NNReal
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedRows (Copy Registered)
open NativeCopiedBoundary (cache edges label Boundary Choice)
open NativeCopiedAdmission (Seen)
open NativeBaseTiming (layout)
open NativeBaseJobs (placed)
open NativeBasePassive (slot key entry Fits Leg Release)
open NativePassiveReceipts (admits)
open NativeBasePropagation (price firing)
open RawRetirement (Protected)
open NativeOldRegistration (base)
open NativeRoles (Role Address)
open ProxyCalendar.ObservedForest (barrier)
open OriginalOutput (Incident)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters} {ε : ℝ} {ep : 0 < ε}

abbrev sentinel (v : Fin n) := slot ⟨v,.sentinel⟩
abbrev early (v : Fin n) := slot ⟨v,.early⟩
abbrev receipt (v : Fin n) := slot ⟨v,.receipt⟩
abbrev earlyClone (v : Fin n) := slot ⟨v,.earlyClone⟩

private theorem diagonal {t : MarkTree.Tree ℝ} (a : MarkTree.Site t) : barrier a a = 0 := by
  induction a with
  | vertex => rfl
  | left _ ih => exact ih
  | right _ ih => exact ih

/-- The raw ticket and observed clock have distinct dense cells. A
common old leaf removes their native LCA fee exactly. -/
theorem alias_admitted {a t : Copy q.addresses.size 1} (y : Seen (layout q params ε ep) a)
    (aligned : base t.role = base a.role) (due : key q params t ≤ y.record.1.key) :
    admits y.root.job.location y.sample t (label q t.site) := by
  have mem := NativeBaseTiming.root_member y
  have ports := NativeBaseJobs.job_ports q params ε _ mem
  have atClock := NativeBaseJobs.address_inverse q params ε _ mem _ a (NativeBaseTiming.assigned y y.root rfl)
  change y.root.job.location.address a = y.sample.reading.address at atClock
  have sameRoot : (placed q params ε).root t = (placed q params ε).root a := by
    change ((NativeBaseJobs.F q params ε).location (base t.role) t.slot).tree =
      ((NativeBaseJobs.F q params ε).location (base a.role) a.slot).tree
    rw [aligned,Subsingleton.elim t.slot a.slot]
  have home := sameRoot.trans y.home.symm
  have same := (NativeBaseJobs.address_eq_base q params ε _ mem t a home y.home.symm).mpr aligned
  apply NativePhysicalCalendar.gate_deadline y.root.job.location (NativeBasePassive.positioned y.opened y.sample y.archived)
  apply Or.inr
  rw [ports]
  refine ⟨home,?_⟩
  change key q params t + barrier (y.root.job.location.address t) y.sample.reading.address ≤ y.record.1.key
  rwa [same,atClock,diagonal,add_zero]

/-- Actual J and E callbacks inherit their respective static host
lower bounds from the calibrated copied forest. -/
theorem sentinel_lower {v : Fin q.addresses.size} (y : Seen (layout q params ε ep) (sentinel v)) :
    (label q (NativeBaseSoftClocks.host q params v) : ℝ) - ((cache q params).get v).envelope.b.eval ≤ y.record.1.key := by
  have lower := NativeCopiedCalibration.seen_lower _ _ (label q) (NativeCopiedBoundary.metric q) y
  have role : (NativeRoles.baselines (geometry q params) (label q) (NativeCopiedBoundary.metric q)).baseline
      (sentinel v).role.index.val = (label q (NativeBaseSoftClocks.host q params v) : ℝ) - ((cache q params).get v).envelope.b.eval := by
    unfold RoleBaselines.Model.baseline NativeRoles.baselines
    simp only [NativeRoles.Address.decode_index]
    rfl
  rwa [role] at lower

theorem early_lower {v : Fin q.addresses.size} (y : Seen (layout q params ε ep) (early v)) :
    (label q (NativeBaseSoftClocks.host q params v) : ℝ) - 16*((cache q params).get v).envelope.beta ≤ y.record.1.key := by
  have lower := NativeCopiedCalibration.seen_lower _ _ (label q) (NativeCopiedBoundary.metric q) y
  have role : (NativeRoles.baselines (geometry q params) (label q) (NativeCopiedBoundary.metric q)).baseline
      (early v).role.index.val = (label q (NativeBaseSoftClocks.host q params v) : ℝ) - 16*((cache q params).get v).envelope.beta := by
    unfold RoleBaselines.Model.baseline NativeRoles.baselines
    simp only [NativeRoles.Address.decode_index]
    rfl
  rwa [role] at lower

private theorem gate_prices (q : mask.Quotient) (params : Parameters) (v : Fin q.addresses.size)
    (high : (NativeSoftBudgets.classifier (geometry q params) (label q)).low v = false)
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) v) :
    key q params (receipt v) ≤ (label q (NativeBaseSoftClocks.host q params v) : ℝ) - ((cache q params).get v).envelope.b.eval ∧
    key q params (earlyClone v) ≤ (label q (NativeBaseSoftClocks.host q params v) : ℝ) - 16*((cache q params).get v).envelope.beta := by
  have threshold := (NativeSoftBudgets.high_iff (geometry q params) (label q) v).mp high
  have rad : ((cache q params).get v).radius = (geometry q params).stage.radii.label v := by rw [NativeRoles.table_read]
  change (label q v : ℝ) + ((geometry q params).stage.radii.label v : ℝ)/64 <
    (label q (NativeBaseSoftClocks.host q params v) : ℝ) at threshold
  rw [←rad] at threshold
  rw [NativeBasePassive.static_key q params (receipt v) (by intro h; cases h),NativeBasePassive.static_key q params (earlyClone v) (by intro h; cases h)]
  change (label q v : ℝ)-((cache q params).get v).radius+((cache q params).get v).envelope.a.eval/4 ≤ _ ∧
    (label q v : ℝ)-((cache q params).get v).radius+((cache q params).get v).envelope.a.eval/4 ≤ _
  constructor <;> linarith [caps.passive,caps.beta,caps.active,((cache q params).get v).radius.coe_nonneg]

theorem sentinel_bank (guard : 1 ≤ params.guard) {start v : Fin q.addresses.size}
    (soft : ((cache q params).get start).hard = false) (release : Release q params ε ep start)
    (path : Protected (· = entry start) (Leg q params ε) (receipt v))
    (high : (NativeSoftBudgets.classifier (geometry q params) (label q)).low v = false)
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) v) (y : Seen (layout q params ε ep) (sentinel v)) :
    y.record.2.bank.done (receipt v) = some (label q v) :=
  (NativeBasePassive.closed guard soft release y.root y.opened y.sample y.archived).2 _ path
    (alias_admitted y rfl ((gate_prices q params v high caps).1.trans (sentinel_lower y)))

theorem early_bank (guard : 1 ≤ params.guard) {start v : Fin q.addresses.size}
    (soft : ((cache q params).get start).hard = false) (release : Release q params ε ep start)
    (path : Protected (· = entry start) (Leg q params ε) (earlyClone v))
    (high : (NativeSoftBudgets.classifier (geometry q params) (label q)).low v = false)
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) v) (y : Seen (layout q params ε ep) (early v)) :
    y.record.2.bank.done (earlyClone v) = some (label q v) :=
  (NativeBasePassive.closed guard soft release y.root y.opened y.sample y.archived).2 _ path
    (alias_admitted y rfl ((gate_prices q params v high caps).2.trans (early_lower y)))

/-- Concrete section 8 constants supply both envelope caps at every
owned input site. -/
theorem paper_caps (q : mask.Quotient) (v : Fin q.addresses.size) :
    let p := NativeRadialCompiler.parameters q.addresses.size
    ∀ j : Fin (geometry q p).bodyCount, (geometry q p).owner.get v = some j →
      NativeSoftBudgets.EnvelopeCaps (geometry q p) v := by
  intro p j owner
  exact NativeSoftBudgets.compiled_caps (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
    p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard p.floor
    (by intro u; simp [p,NativeRadialCompiler.parameters]; norm_num) (NativeRadialCompiler.guard_constants q) v j owner

private theorem routed (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε) :
    NativeCopiedProxyTimes.Routing (layout q params ε ep) := by
  refine ⟨fun _ mem => NativeBaseJobs.job_destination q params ε _ mem,fun _ mem => NativeBaseJobs.address_inverse q params ε _ mem,?_⟩
  intro job mem
  have positive := NativeBaseJobs.job_widths q params ε _ mem
  have nn (t : MarkTree.Tree ℝ) (h : CompleteNativeGrid.PositiveWidths t) : ProxyCalendar.ObservedForest.Nonnegative t := by
    induction t with
    | vertex => trivial
    | join l _ r il ir => exact ⟨h.1.le,il h.2.1,ir h.2.2⟩
  exact nn _ positive

private theorem ready_compiled {j : Fin (geometry q params).bodyCount} {x y : Fin q.addresses.size}
    (tail : NativeBodyPaths.BodySite (geometry q params) j x) (head : NativeBodyPaths.BodySite (geometry q params) j y)
    (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph (edges q)) i x ((edges q).get i).weight y)
    {role : Role} (active : NativeActivePropagation.ActiveHead role) :
    NativeReadyRegistration.readyOperation i edge active ∈ NativeRoles.operations (edges q) (cache q params) params.guard := by
  apply NativeRoles.directed_mem_operations (cache q params) params.guard i edge
  have inside := NativeRoles.interior_of_body (cache q params) tail.1 head.1 tail.2 head.2
  unfold NativeRoles.directed
  simp only [inside,ite_true,List.mem_append]
  apply Or.inr
  apply List.mem_flatMap.mpr
  refine ⟨⟨.receipt,.ready⟩,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),?_⟩
  apply List.mem_map.mpr
  refine ⟨⟨role,.scalar active.real⟩,?_,rfl⟩
  rcases active with eq | eq | eq <;> subst role
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The original tight edge selects and sends its own registered J row.
The caller pays only the support-width upper bound, independently of
which compatible sentinel physically consumed this receipt first. -/
theorem ready_edge (guard : 1 ≤ params.guard) {j : Fin (geometry q params).bodyCount} {x y : Fin q.addresses.size}
    (tail : NativeBodyPaths.BodySite (geometry q params) j x) (head : NativeBodyPaths.BodySite (geometry q params) j y)
    (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph (edges q)) i x ((edges q).get i).weight y)
    (tight : label q x + ((edges q).get i).weight = label q y)
    {role : Role} (active : NativeActivePropagation.ActiveHead role) (writer : Seen (layout q params ε ep) (sentinel x))
    (read : writer.record.2.bank.done (receipt x) = some (label q x)) (limit : ℝ)
    (paid : writer.record.1.key + NativeBasePassive.fee q params ε (sentinel x) ((edges q).get i).weight (slot ⟨y,role⟩) ≤ limit)
    (value : (label q y : ℝ) + (NativeRoles.phase (cache q params) ⟨y,role⟩).offset ≤ limit) :
    ∃ receiver : Seen (layout q params ε ep) (slot ⟨y,role⟩), receiver.record.1.key ≤ limit := by
  let L := layout q params ε ep
  let headCopy := slot ⟨y,role⟩
  let op := NativeReadyRegistration.readyOperation i edge active
  have built := ready_compiled tail head i edge active
  obtain ⟨k,numbered⟩ := NativeBaseHardPaths.numbered built
  let d := NativeOldRegistration.Demand.original k op
  let row : Registered (edges q) 1 := ⟨k,op,0,0,0⟩
  have registered : row ∈ NativeCopiedRows.register (NativeRoles.operations (edges q) (cache q params) params.guard)
      L.placement L.permits := NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard
        (fun a => a.role.index.val) d numbered
  have chosen : NativeCopiedProxyTimes.Selected L writer row (label q x) :=
    ⟨registered,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,read,active.real,rfl⟩
  have same : (placed q params ε).root (sentinel x) = (placed q params ε).root headCopy :=
    NativeBasePropagation.operation_root q params ε op built
  have positive : 0 < ((edges q).get i).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  have different : x ≠ y := fun eq => (ne_of_lt (lt_add_of_pos_right (label q x) positive)) (tight.trans (congrArg (label q) eq.symm)).symm
  have distinct : sentinel x ≠ row.head := fun h => different (congrArg Copy.site h)
  have allocated : NativeBaseJobs.real (cache q params) headCopy.role = true := by
    rcases active with eq | eq | eq <;> subst role <;>
      simp [headCopy,NativeBaseJobs.real,NativeRoles.available,head.1,Role.real]
  have member := NativeBaseTiming.root_member writer
  have atHead := same.symm.trans writer.home.symm
  have barrierPaid := NativeBaseTiming.pointer_barrier member d numbered (sentinel x) headCopy rfl rfl writer.home.symm atHead
  have start := NativeBaseJobs.address_inverse q params ε _ member _ (sentinel x) (NativeBaseTiming.assigned writer writer.root rfl)
  change writer.root.job.location.address (sentinel x) = writer.sample.reading.address at start
  rw [start,NativeBaseHardPaths.support_height] at barrierPaid
  have bounded : NativeCopiedProxyTimes.charge q params row (label q x) ≤ limit := by
    change (label q x : ℝ) + ((edges q).get i).weight + _ ≤ limit
    rw [←NNReal.coe_add,tight]
    exact value
  exact NativeCopiedProxyTimes.shared L (NativeBaseJobs.ordered _ _ _ _) (routed q params ε ep) writer row (label q x)
    chosen same distinct (NativeBaseJobs.covers _ _ _ _ headCopy allocated) limit
      ((add_le_add le_rfl barrierPaid).trans paid) bounded

/-- A true high receipt and one paid original same-body edge suffice
to reach the requested J, E or H. Neither end assumes a retired bit,
an offer, an opened receiver nor a callback serial. -/
theorem high_edge (guard : 1 ≤ params.guard) {start x y : Fin q.addresses.size}
    (soft : ((cache q params).get start).hard = false) (release : Release q params ε ep start)
    (path : Protected (· = entry start) (Leg q params ε) (receipt x))
    (high : (NativeSoftBudgets.classifier (geometry q params) (label q)).low x = false)
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) x)
    {j : Fin (geometry q params).bodyCount} (tail : NativeBodyPaths.BodySite (geometry q params) j x)
    (head : NativeBodyPaths.BodySite (geometry q params) j y) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i x ((edges q).get i).weight y)
    (tight : label q x + ((edges q).get i).weight = label q y)
    {role : Role} (active : NativeActivePropagation.ActiveHead role) (limit : ℝ)
    (paid : NativeCopiedCalibration.roleForce q params (sentinel x) +
      NativeBasePassive.fee q params ε (sentinel x) ((edges q).get i).weight (slot ⟨y,role⟩) ≤ limit)
    (value : (label q y : ℝ) + (NativeRoles.phase (cache q params) ⟨y,role⟩).offset ≤ limit) :
    ∃ receiver : Seen (layout q params ε ep) (slot ⟨y,role⟩), receiver.record.1.key ≤ limit := by
  have live : NativeBaseJobs.real (cache q params) (sentinel x).role = true := by
    simp [NativeBaseJobs.real,NativeRoles.available,tail.1,Role.real]
  obtain ⟨writer⟩ := NativeBasePropagation.observed q params ε ep (sentinel x) live
  exact ready_edge guard tail head i edge tight active writer (sentinel_bank guard soft release path high caps writer)
    limit ((add_le_add (NativeBaseTiming.force_bound writer) le_rfl).trans paid) value

end UndirectedSSSP.NativeBaseHigh
