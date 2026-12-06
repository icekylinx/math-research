import NativeBaseHardPaths
import NativeRadialCompiler
import NativeSoftBudgets

/-! Low soft clocks in the ordinary source-rooted geometry. Every soft
site retains its true host hook. Its independent original-edge raw write
can be paid separately at the real late terminal. -/

noncomputable section
namespace UndirectedSSSP.NativeBaseSoftClocks

open scoped NNReal
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedRows (Copy Registered)
open NativeCopiedBoundary (cache edges label)
open NativeCopiedAdmission (Seen)
open NativeBaseTiming (layout inRoot literal)
open NativeBaseHardPaths (hard Marked Path)
open NativeCopiedReceipts (compiled)
open NativeOldRegistration (Demand)
open OriginalOutput (Incident)
open ProxyCalendar.ObservedForest (barrier)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters} {ε : ℝ} {ep : 0 < ε}

abbrev late (v : Fin n) : Copy n 1 := ⟨⟨v,.late⟩,0⟩
abbrev host (q : mask.Quotient) (params : Parameters) (v : Fin q.addresses.size) :=
  ((cache q params).get v).host

theorem late_real {v : Fin q.addresses.size} (soft : ((cache q params).get v).hard = false) :
    NativeBaseJobs.real (cache q params) (late v).role = true := by
  simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,soft]

theorem host_marked (q : mask.Quotient) (params : Parameters) (v : Fin q.addresses.size) :
    Marked q params (host q params v) := by
  unfold Marked
  rw [NativeRoles.table_read]
  exact (NativeRoles.host_sound (geometry q params) v).1

theorem low_clock {v : Fin q.addresses.size} (soft : ((cache q params).get v).hard = false)
    (guard : 1 ≤ params.guard) (small : ε ≤ 1/32)
    (classified : (NativeSoftBudgets.classifier (geometry q params) (label q)).low v = true)
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) v)
    (x : Seen (layout q params ε ep) (hard (host q params v)))
    (direct : x.record.2.direct (hard (host q params v)) = some (label q (host q params v)))
    (clock : x.record.1.key ≤ (label q (host q params v) : ℝ))
    (y : Seen (layout q params ε ep) (late v)) :
    y.record.1.key ≤ NativeSoftBudgets.lowLimit (geometry q params) (label q) v := by
  let g := geometry q params
  let data := cache q params
  let L := layout q params ε ep
  let wake : NativeRoles.Wake q.addresses.size := ⟨host q params v,v,(data.get v).envelope.beta⟩
  let d : Demand (edges q) := .host wake
  have gen : d.Generated params.guard data := NativeRoles.wake_registered g v (by
    change ((NativeRoles.table g).get v).hard = false at soft
    rwa [NativeRoles.table_read] at soft)
  let source := hard (host q params v)
  let target := NativeCopiedRows.fire data (NativeBaseJobs.placed q params ε) (late v)
  let batch : PhysicalBusiness.Batch (OriginalRows.graph (edges q)) Copy.site :=
    ⟨source,.direct source.index.val,[.hostWake target wake.beta]⟩
  have installed : batch ∈ (compiled L).batches :=
    NativeBaseForest.installed g ε ep.le params.guard guard (fun a => a.role.index.val) d gen
  let p := label q (host q params v)
  have fixed := ExteriorWrites.direct_source batch x.record.1 x.record.2 p
    (congrArg PhysicalBusiness.Donor.direct x.address.symm) direct
  have stored : literal x (late v) ((p : ℝ)+16*wake.beta) ∈ x.root.after.offers :=
    NativeActivePropagation.written_at_cut (compiled L) L.seeds (NativeCopiedAdmission.jobs L)
      (GraphForest.initial L.source) x.root x.opened x.sample x.archived batch installed p fixed
      (.hostWake target wake.beta) (List.mem_singleton_self _) target _ rfl
  have origin := x.shared (NativeBaseJobs.ordered q params ε _) y
    ((NativeBasePropagation.same_root q params ε source (NativeBaseHardPaths.hard_real (host_marked q params v))).trans
      (NativeBasePropagation.same_root q params ε (late v) (late_real soft)).symm)
  have obstacle := NativeBaseTiming.admitted_barrier d gen x y rfl rfl origin
  let rad : ℝ := (data.get v).radius
  have height : (NativeBaseForest.link g ε params.guard d).height = ε*(rad+rad)/5 := by
    change ε*(((data.get v).radius + (data.get v).radius : ℝ≥0) : ℝ)/5 = _
    rw [NNReal.coe_add]
  have rr : 0 ≤ rad := (data.get v).radius.coe_nonneg
  have baseline : (p : ℝ) ≤ (label q v : ℝ)+rad/64 := by
    have low := (NativeSoftBudgets.low_iff g (label q) v).mp classified
    have radRead : rad = (g.stage.radii.label v : ℝ) := by
      change (((NativeRoles.table g).get v).radius : ℝ) = _
      rw [NativeRoles.table_read]
    rw [radRead]
    exact low
  have paid : x.record.1.key + barrier x.sample.reading.address (inRoot y x.root origin).reading.address ≤
      NativeSoftBudgets.lowLimit g (label q) v := by
    rw [height] at obstacle
    change _ ≤ (label q v : ℝ)+2*rad/64
    have upper := mul_le_mul_of_nonneg_right small (add_nonneg rr rr)
    change x.record.1.key ≤ (p : ℝ) at clock
    linarith only [obstacle,upper,baseline,rr,clock]
  have distinct : source ≠ late v := by
    intro eq
    cases congrArg (fun a => a.role.role) eq
  exact NativeBaseTiming.offer_deadline x y origin distinct _ _ paid
    (NativeSoftBudgets.wake_scalar (label q) classified caps) stored

/-- The concrete paper parameters supply the budget cap and the actual
hard prefix supplies the host bank. The registered hook, order and
reachability at the soft site all follow in this layout. -/
theorem paper_low (compare : DecidableLE ℝ) (q : mask.Quotient) (ε : ℝ) (ep : 0 < ε) (small : ε ≤ 1/32)
    (v : Fin q.addresses.size) :
    let params := NativeRadialCompiler.parameters q.addresses.size
    let g := geometry q params
    ∀ j : Fin g.bodyCount, g.owner.get v = some j →
      (NativeSoftBudgets.classifier g (label q)).low v = true →
      Path q params (host q params v) →
      ∃ y : Seen (layout q params ε ep) (late v), y.record.1.key ≤ NativeSoftBudgets.lowLimit g (label q) v := by
  intro params g j owned low path
  have caps := NativeSoftBudgets.compiled_caps (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
    params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard params.floor
    (by intro u; simp [params,NativeRadialCompiler.parameters]; norm_num) (NativeRadialCompiler.guard_constants q)
    v j owned
  have soft : ((cache q params).get v).hard = false := by
    rw [NativeRoles.table_read]
    apply Bool.eq_false_of_not_eq_true
    intro hard
    have none := (NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
      params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard
      params.envelopeDenominator params.floor v).mpr hard
    exact (Option.some_ne_none j) (owned.symm.trans none)
  have guard : 1 ≤ params.guard := by norm_num [params,NativeRadialCompiler.parameters]
  obtain ⟨x⟩ := NativeBasePropagation.observed q params ε ep (hard (host q params v)) (NativeBaseHardPaths.hard_real path.mark)
  obtain ⟨price,key⟩ := NativeBaseHardPaths.propagate (ep := ep) compare (small.trans (by norm_num)) guard path x
  obtain ⟨y⟩ := NativeBasePropagation.observed q params ε ep (late v) (late_real soft)
  exact ⟨y,low_clock soft guard small low caps x price key.le y⟩

theorem late_lower {v : Fin q.addresses.size} (y : Seen (layout q params ε ep) (late v)) :
    (label q (host q params v) : ℝ) + 16*((cache q params).get v).envelope.beta ≤ y.record.1.key := by
  have low := NativeCopiedCalibration.seen_lower _ _ (label q) (NativeCopiedBoundary.metric q) y
  have atRole : (NativeRoles.baselines (geometry q params) (label q) (NativeCopiedBoundary.metric q)).baseline
      (late v).role.index.val = (label q (host q params v) : ℝ) + 16*((cache q params).get v).envelope.beta := by
    unfold RoleBaselines.Model.baseline NativeRoles.baselines
    simp only [NativeRoles.Address.decode_index]
    rfl
  rwa [atRole] at low

/-- A direct original incidence writes the late terminal's own bank.
Its static margin compares the guide-tree width with the edge slack
and the head budget. The hard host may differ from the raw writer. -/
theorem late_bank (compare : DecidableLE ℝ) (guard : 1 ≤ params.guard) {u v : Fin q.addresses.size}
    (path : Path q params u) (soft : ((cache q params).get v).hard = false) (small : ε ≤ 1)
    (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v)
    (margin : let w : ℝ := ((edges q).get i).weight
      let rad : ℝ := ((cache q params).get v).radius
      ε*(w+rad)/5 < w-rad+16*((cache q params).get v).envelope.beta)
    (y : Seen (layout q params ε ep) (late v)) : y.record.2.direct (late v) = some (label q v) := by
  let data := cache q params
  let weights := edges q
  let g := geometry q params
  let L := layout q params ε ep
  let sender : NativeRoles.Source q.addresses.size := ⟨.hard,.direct ⟨u,.hard⟩⟩
  let raw := NativeRoles.attach weights i u v edge sender ⟨.late,.write .direct⟩
  have generated := (NativeRoles.exterior_late_target data params.guard i edge (NativeRoles.boundary_of_hard_left data path.mark)
    soft (NativeRoles.exterior_hard_source data params.guard path.mark)).1
  obtain ⟨k,gen⟩ := NativeBaseHardPaths.numbered generated
  let command : Registered weights 1 := ⟨k,raw,0,0,0⟩
  have reg := NativeBaseForest.installed g ε ep.le params.guard guard (fun a => a.role.index.val) (.original k raw) gen
  obtain ⟨x⟩ := NativeBasePropagation.observed q params ε ep (hard u) (NativeBaseHardPaths.hard_real path.mark)
  obtain ⟨read,onTime⟩ := NativeBaseHardPaths.propagate (ep := ep) compare small guard path x
  have donor : NativeCopiedReceipts.Callback (NativeBaseJobs.placed q params ε) command x.record (label q u) :=
    .direct ⟨u,.hard⟩ rfl rfl x.address.symm read
  have ord := NativeBaseJobs.ordered q params ε (NativeBaseJobs.widths _ _ _ ep)
  have same : y.root = x.root := x.shared ord y (NativeBasePropagation.operation_root q params ε raw generated)
  have obstacle := NativeBaseTiming.admitted_barrier (.original k raw) gen x y rfl rfl same
  let w : ℝ := (weights.get i).weight
  let rad : ℝ := (data.get v).radius
  have height : (NativeBaseForest.link g ε params.guard (.original k raw)).height = ε*(w+rad)/5 := by
    rw [NativeBaseHardPaths.support_height]
    change ε*(((data.get u).radius+(weights.get i).weight+(data.get v).radius : ℝ≥0) : ℝ)/5 = _
    rw [NativeDelays.hard_radius_zero _ _ path.mark,zero_add,NNReal.coe_add]
  rw [height] at obstacle
  have arm := (NativeRoles.host_sound g v).2
  have via := (NativeCopiedBoundary.metric q v).2 _
    ((NativeCopiedBoundary.metric q (host q params v)).1.append arm)
  have reach : (label q v : ℝ) ≤ (label q (host q params v) : ℝ) + rad := by exact_mod_cast via
  have step : (label q u : ℝ) + w = (label q v : ℝ) := by
    change (label q u : ℝ) + (((edges q).get i).weight : ℝ) = _
    exact_mod_cast tight
  have low := late_lower y
  change ε*(w+rad)/5 < w-rad+16*(data.get v).envelope.beta at margin
  have gap : x.record.1.key + barrier x.sample.reading.address (inRoot y x.root same).reading.address <
      y.record.1.key := by linarith only [onTime,obstacle,low,step,reach,margin]
  exact NativeCopiedAdmission.read compare L ord (NativeCopiedBoundary.potential q) x y command donor
    reg (lane := .direct) rfl tight (.same same (NativeBaseTiming.tree_nonnegative x) gap)

/-- Every hard-to-soft tight edge of weight at least twice the head
radius pays the direct terminal bank at every scale up to one. -/
theorem long_margin (q : mask.Quotient) (params : Parameters) (v : Fin q.addresses.size) (w : ℝ≥0)
    (positive : 0 < w) (long : 2*((cache q params).get v).radius ≤ w) (small : ε ≤ 1) :
    ε*((w : ℝ)+((cache q params).get v).radius)/5 <
      (w : ℝ)-((cache q params).get v).radius+16*((cache q params).get v).envelope.beta := by
  have interval : 2*(((cache q params).get v).radius : ℝ) ≤ w := by exact_mod_cast long
  have length : 0 < (w : ℝ) := by exact_mod_cast positive
  have amount := NativeDelays.cached_beta_nonneg (geometry q params) v
  have scaled := mul_le_mul_of_nonneg_right small (add_nonneg length.le ((cache q params).get v).radius.coe_nonneg)
  linarith

/-- A true hard prefix, followed by one geometrically payable exterior
edge into this soft site, supplies its late direct exterior donor. -/
structure Arrival (q : mask.Quotient) (params : Parameters) (ε : ℝ) (v : Fin q.addresses.size) where
  fromSite : Fin q.addresses.size
  prefixPath : Path q params fromSite
  soft : ((cache q params).get v).hard = false
  edgeId : Fin q.packed.size
  edge : Incident (OriginalRows.graph (edges q)) edgeId fromSite ((edges q).get edgeId).weight v
  tight : label q fromSite + ((edges q).get edgeId).weight = label q v
  margin : let w : ℝ := ((edges q).get edgeId).weight
    let rad : ℝ := ((cache q params).get v).radius
    ε*(w+rad)/5 < w-rad+16*((cache q params).get v).envelope.beta

open NativeCopiedBoundary (Boundary Choice)
open NativeBasePropagation (price firing)

def chooseLate (e : Boundary q params) (soft : ((cache q params).get e.pred.tail).hard = false) : Choice e :=
  ⟨⟨.late,.direct ⟨e.pred.tail,.late⟩⟩,NativeRoles.exterior_late_direct_source _ _ soft⟩

theorem price_of_arrival (compare : DecidableLE ℝ) (small : ε ≤ 1) (guard : 1 ≤ params.guard)
    (e : Boundary q params) (reach : Arrival q params ε e.pred.tail) :
    price ε ep e (chooseLate e reach.soft) = some (label q e.pred.tail) := by
  exact late_bank (ep := ep) compare guard reach.prefixPath reach.soft small reach.edgeId reach.edge reach.tight
    reach.margin (firing ε ep e (chooseLate e reach.soft))

/-- Original numbered output is checked if each required boundary
parent has a hard-prefix bank or a soft late bank paid by its direct
entry. Arbitrary subsequent suffixes within one body are retained. -/
theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (ε : ℝ)
    (ep : 0 < ε) (small : ε ≤ 1) (guard : 1 ≤ params.guard) (compare : DecidableLE ℝ) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    (∀ e : Boundary q params, Path q params e.pred.tail ∨ Nonempty (Arrival q params ε e.pred.tail)) →
      OutputChecker.check (NativeBaseJobs.solve es s params ε ep compare) s = true := by
  intro q upstream
  classical
  have offers (e : Boundary q params) : ∃ w : Choice e, price ε ep e w = some (label q e.pred.tail) := by
    rcases upstream e with path | present
    · let w : Choice e := ⟨⟨.hard,.direct ⟨e.pred.tail,.hard⟩⟩,NativeRoles.exterior_hard_source _ _ path.mark⟩
      exact ⟨w,NativeBaseHardPaths.price_of_path compare small guard e w path⟩
    · let arrives := Classical.choice present
      exact ⟨_,price_of_arrival compare small guard e arrives⟩
  exact NativeBasePropagation.finish_checked compare q params ε ep guard (fun e => (offers e).choose)
    (fun e _ => (offers e).choose_spec)

end UndirectedSSSP.NativeBaseSoftClocks
