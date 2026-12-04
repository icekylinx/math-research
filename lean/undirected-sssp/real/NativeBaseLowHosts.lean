import NativeBaseReentries

/-! A low site's independently computed hard host is a predecessor in
the paper's protected height, even if it has greater source distance.
The same induction supplies its actual hard bank and the station's H
clock. Short original edges out of low sites can use that earlier time. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeBaseLowHosts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedBoundary (cache edges label)
open NativeCopiedAdmission (Seen)
open NativeBaseTiming (layout)
open NativeBaseReentries (Timed limit rad floor PaysAt)
open NativeStationRows (Flavor)
open NativeBaseSoftClocks (host late)
open NativeBaseHardPaths (hard)
open OriginalOutput (Incident IsDistance)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {p : Parameters} {ε : ℝ} {ep : 0 < ε}

abbrev low (q : mask.Quotient) (p : Parameters) := (NativeSoftBudgets.classifier (geometry q p) (label q)).low
abbrev height (q : mask.Quotient) (p : Parameters) := NativeShortestDependencies.height (geometry q p) (label q)

def cap (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : ℝ :=
  if ((cache q p).get v).hard then limit q p v else if low q p v then NativeSoftBudgets.lowLimit (geometry q p) (label q) v else limit q p v

structure Clocked (q : mask.Quotient) (p : Parameters) (ε : ℝ) (ep : 0 < ε) (v : Fin q.addresses.size)
    extends Timed q p ε ep v where
  upper : event.record.1.key ≤ cap q p v

/-- The observed hard donor can itself have arrived after any number
of exterior entries, including previous soft terminal clones. -/
theorem hard_clock {v : Fin q.addresses.size} (st : Timed q p ε ep v) (marked : ((cache q p).get v).hard = true) :
    ∃ x : Seen (layout q p ε ep) (hard v), x.record.2.direct (hard v) = some (label q v) ∧ x.record.1.key ≤ (label q v : ℝ) := by
  obtain ⟨⟨f,ok,x,read⟩,due⟩ := st
  cases f with
  | hard =>
    refine ⟨x,read,?_⟩
    simpa [limit,NativeBaseReentries.station,NativeBasePropagation.station,marked,NativeRoles.phase,PhysicalBusiness.Phase.offset] using due
  | directH | terminalH => exact (Bool.false_ne_true ((show ((cache q p).get v).hard = false from ok).symm.trans marked)).elim

private theorem host_rank {N M K : Nat} {z : Fin N} {input : OriginalMarks.Original N M} {prep : OriginalMarks.Prepared input z K}
    (g : HardeningPipeline.Geometry input prep) (dist : Fin N → ℝ≥0) (positive : ∀ i, 0 < (input i).cost)
    (v : Fin N) (soft : ((NativeRoles.table g).get v).hard = false) (classified : (NativeSoftBudgets.classifier g dist).low v = true) :
    NativeShortestDependencies.height g dist (NativeSoftDemand.Host g v) < NativeShortestDependencies.height g dist v := by
  have hostHard := (NativeRoles.host_sound g v).1
  have zero : NativeShortestDependencies.radius g (NativeSoftDemand.Host g v) = 0 := by
    have atHost := NativeDelays.hard_radius_zero g (NativeSoftDemand.Host g v)
      (by rw [NativeRoles.table_read]; exact hostHard)
    rw [NativeRoles.table_read] at atHost
    exact atHost
  have target : g.stage.hard.get v = false := by simpa only [NativeRoles.table_read] using soft
  have pos := NativeBodyMemory.radius_positive_of_soft g positive v target
  change (0 : ℝ) < (g.stage.radii.label v : ℝ) at pos
  have strict : 0 < g.stage.radii.label v := by exact_mod_cast pos
  exact NativeShortestDependencies.low_hook_height_lt g dist (x := NativeSoftDemand.Host g v) (y := v) zero strict
    ((NativeSoftBudgets.classifier g dist).hosts v classified)

theorem host_before {v : Fin q.addresses.size} (soft : ((cache q p).get v).hard = false) (classified : low q p v = true) :
    height q p (host q p v) < height q p v :=
  host_rank (geometry q p) (label q) (NativeGroupedSolve.positive q) v soft classified

theorem by_host (guard : 1 ≤ p.guard) (small : ε ≤ 1/32) {v : Fin q.addresses.size} (soft : ((cache q p).get v).hard = false)
    (classified : low q p v = true) (amount : NativeSoftBudgets.EnvelopeCaps (geometry q p) v)
    (arrived : Timed q p ε ep (host q p v)) (y : Seen (layout q p ε ep) (late v)) :
    y.record.1.key ≤ NativeSoftBudgets.lowLimit (geometry q p) (label q) v := by
  obtain ⟨x,read,deadline⟩ := hard_clock arrived (NativeBaseSoftClocks.host_marked q p v)
  exact NativeBaseSoftClocks.low_clock soft guard small classified amount x read deadline y

theorem refine_clock (guard : 1 ≤ p.guard) (small : ε ≤ 1/32) {v : Fin q.addresses.size} (st : Timed q p ε ep v)
    (caps : ((cache q p).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) v)
    (hosts : ((cache q p).get v).hard = false → low q p v = true → Nonempty (Timed q p ε ep (host q p v))) :
    Nonempty (Clocked q p ε ep v) := by
  refine ⟨⟨st,?_⟩⟩
  cases bit : ((cache q p).get v).hard with
  | true => simpa [cap,bit] using st.deadline
  | false =>
    cases classified : low q p v with
    | false => simpa [cap,bit,classified] using st.deadline
    | true =>
      simp only [cap,bit,Bool.false_eq_true,ite_false,classified,ite_true]
      obtain ⟨hostStation⟩ := hosts bit classified
      obtain ⟨⟨f,ok,x,read⟩,due⟩ := st
      cases f with
      | hard => exact (Bool.false_ne_true (bit.symm.trans (show ((cache q p).get v).hard = true from ok))).elim
      | directH | terminalH => exact by_host guard small bit classified (caps bit) hostStation x

/-- Every input predecessor with a positive weight strictly advances
the same protected height used for the independent host. -/
theorem earlier {u v : Fin q.addresses.size} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v) : height q p u < height q p v := by
  exact NativeShortestDependencies.edge_height_lt (geometry q p) (label q) (x := u) (y := v) (i := i) edge (by
    simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i) tight

theorem start (compare : DecidableLE ℝ) : Nonempty (Timed q p ε ep q.source) := by
  have marked := NativeBaseHardPaths.start_marked q p
  obtain ⟨x⟩ := NativeBasePropagation.observed q p ε ep (hard q.source) (NativeBaseHardPaths.hard_real marked)
  have read := (NativeCopiedReceipts.source_read compare (layout q p ε ep)).2 _ (x.sampled compare)
  have zero := (NativeCopiedBoundary.potential q).source
  have pin : ((cache q p).get q.source).hard = true := marked
  refine ⟨⟨⟨.hard,marked,x,read.trans (congrArg some zero.symm)⟩,?_⟩⟩
  simpa [limit,NativeBaseReentries.station,NativeBasePropagation.station,pin,NativeRoles.phase,PhysicalBusiness.Phase.offset,zero]
    using NativeBaseTiming.source_key (ep := ep) x

abbrev Prior (q : mask.Quotient) (p : Parameters) (ε : ℝ) (ep : 0 < ε) (v : Fin q.addresses.size) : Prop :=
  ∀ u, height q p u < height q p v → Nonempty (Clocked q p ε ep u)

theorem prior_host {v : Fin q.addresses.size} (prior : Prior q p ε ep v) (soft : ((cache q p).get v).hard = false)
    (classified : low q p v = true) : Nonempty (Timed q p ε ep (host q p v)) :=
  (prior (host q p v) (host_before (q := q) (p := p) (v := v) soft classified)).map Clocked.toTimed

theorem parent_step (compare : DecidableLE ℝ) (guard : 1 ≤ p.guard) {v : Fin q.addresses.size}
    (away : v ≠ q.source) (prior : Prior q p ε ep v) (caps : ((cache q p).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) v)
    (payment : let e := NativeCopiedBoundary.parent q v away; PaysAt q p ε (cap q p e.tail) e.tail ((edges q).get e.id).weight v) :
    Nonempty (Timed q p ε ep v) := by
  let e := NativeCopiedBoundary.parent q v away
  have lower : height q p e.tail < height q p v := earlier (q := q) (p := p) e.id e.edge e.tight
  obtain ⟨old⟩ := prior e.tail lower
  exact NativeBaseReentries.step_at (q := q) (params := p) (ep := ep) compare guard old.toTimed.toStation (cap q p e.tail)
    old.upper e.id e.edge e.tight payment caps

/-- The receiver and any hard host are obtained by the actual paper
height induction. A low donor can use its true early wake on every
subsequent numbered parent edge. -/
theorem reached (compare : DecidableLE ℝ) (guard : 1 ≤ p.guard) (small : ε ≤ 1/32)
    (caps : ∀ v, ((cache q p).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) v)
    (payments : ∀ v (away : v ≠ q.source), let e := NativeCopiedBoundary.parent q v away
      PaysAt q p ε (cap q p e.tail) e.tail ((edges q).get e.id).weight v) (v : Fin q.addresses.size) :
    Nonempty (Clocked q p ε ep v) := by
  have act (a : Fin q.addresses.size) (prior : Prior q p ε ep a) : Nonempty (Clocked q p ε ep a) := by
    have raw : Nonempty (Timed q p ε ep a) := by
      by_cases src : a = q.source
      · subst a; exact start (q := q) (p := p) (ep := ep) compare
      · exact parent_step (q := q) (p := p) (ep := ep) compare guard src prior (caps a) (payments a src)
    obtain ⟨st⟩ := raw
    exact refine_clock (q := q) (p := p) (ep := ep) guard small st (caps a) (prior_host (v := a) prior)
  exact NativeShortestDependencies.demands (geometry q p) (label q) (fun z => Nonempty (Clocked q p ε ep z)) act v

def LowOrHard (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : Prop :=
  ((cache q p).get v).hard = true ∨ low q p v = true

theorem cap_le_limit (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : cap q p v ≤ limit q p v := by
  cases marked : ((cache q p).get v).hard with
  | true => simp [cap,marked]
  | false =>
    cases bit : low q p v with
    | false => simp [cap,marked,bit]
    | true =>
      simp only [cap,marked,Bool.false_eq_true,ite_false,bit,ite_true]
      have actual : limit q p v = (label q v : ℝ) + (rad q p v + 16*((cache q p).get v).envelope.beta) := by
        simp [limit,NativeBaseReentries.station,NativeBasePropagation.station,marked,NativeRoles.phase,PhysicalBusiness.Phase.offset,rad]
      rw [actual]
      change (label q v : ℝ) + 2*rad q p v/64 ≤ _
      have radius : 0 ≤ rad q p v := ((cache q p).get v).radius.coe_nonneg
      linarith [NativeDelays.cached_beta_nonneg (geometry q p) v]

private theorem lower_cap (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) (mode : LowOrHard q p v) :
    cap q p v ≤ (label q v : ℝ) + rad q p v/32 := by
  cases marked : ((cache q p).get v).hard with
  | true =>
    simp [cap,limit,NativeBaseReentries.station,NativeBasePropagation.station,marked,NativeRoles.phase,PhysicalBusiness.Phase.offset,rad]
    positivity
  | false =>
    have bit : low q p v = true := mode.resolve_left (by rw [marked]; decide)
    simp only [cap,marked,Bool.false_eq_true,ite_false,bit,ite_true]
    change (label q v : ℝ) + 2*rad q p v/64 ≤ _
    linarith

private theorem minimum (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size)
    (passive : ((cache q p).get v).hard = false → 0 ≤ ((cache q p).get v).envelope.a.eval) :
    (label q v : ℝ) - rad q p v ≤ floor q p v := by
  cases marked : ((cache q p).get v).hard with
  | true => simp [floor,marked,rad]
  | false =>
    simp only [floor,marked,Bool.false_eq_true,ite_false]
    apply le_min _ le_rfl
    rw [NativeBasePassive.static_key _ _ _ (by intro h; cases h)]
    change (label q v : ℝ) - rad q p v ≤ (label q v : ℝ)-rad q p v+((cache q p).get v).envelope.a.eval/4
    linarith [passive marked]

/-- A low or hard donor pays without a position hypothesis as soon as
the original edge spans twice the head's radius. In particular every
such tight edge into a hard station is paid. The tail radius can be
arbitrarily larger than the head radius. -/
theorem low_edge (q : mask.Quotient) (p : Parameters) (ε : ℝ) (small : ε ≤ 1/32) {u v : Fin q.addresses.size}
    (mode : LowOrHard q p u) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v) (span : 2*rad q p v ≤ ((edges q).get i).weight)
    (passive : ((cache q p).get v).hard = false → 0 ≤ ((cache q p).get v).envelope.a.eval) :
    PaysAt q p ε (cap q p u) u ((edges q).get i).weight v := by
  apply Or.inl
  apply lt_of_lt_of_le _ (minimum q p v passive)
  let w : ℝ := ((edges q).get i).weight
  have trueEdge : (label q u : ℝ)+w = (label q v : ℝ) := by dsimp only [w]; exact_mod_cast tight
  have positive : 0 < w := by
    have nn : 0 < ((edges q).get i).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
    exact_mod_cast nn
  have triangle : rad q p u ≤ rad q p v+w := by
    have near := NativeShortestDependencies.radius_le_of_edge (geometry q p) edge
    simp only [rad,cache,NativeRoles.table_read,w]
    exact_mod_cast near
  have ru : 0 ≤ rad q p u := ((cache q p).get u).radius.coe_nonneg
  have rv : 0 ≤ rad q p v := ((cache q p).get v).radius.coe_nonneg
  have scaled := mul_le_mul_of_nonneg_right small (add_nonneg (add_nonneg ru positive.le) rv)
  have width : NativeBaseReentries.width q p ε u ((edges q).get i).weight v = ε*(rad q p u+w+rad q p v)/5 := by
    simp only [NativeBaseReentries.width,rad,w,NNReal.coe_add]
  rw [width]
  change 2*rad q p v ≤ w at span
  linarith only [lower_cap q p u mode,scaled,positive,trueEdge,triangle,span,ru,rv]

private theorem earlier_payment {u v : Fin q.addresses.size} {w : ℝ≥0} {x y : ℝ} (order : x ≤ y)
    (paid : PaysAt q p ε y u w v) : PaysAt q p ε x u w v := by
  rcases paid with support | ⟨δ,nn,room,test⟩
  · exact .inl ((add_le_add order le_rfl).trans_lt support)
  · exact .inr ⟨δ,nn,(add_le_add order le_rfl).trans_lt room,test⟩

/-- The only canonical parent payments left to check have short total
support and, for every low or hard tail, an edge shorter than twice the
head radius. Hard-target parents with a low or hard tail are automatic. -/
theorem paper_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (ε : ℝ) (ep : 0 < ε) (small : ε ≤ 1/32) (compare : DecidableLE ℝ) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    let p := NativeRadialCompiler.parameters q.addresses.size
    (∀ v (away : v ≠ q.source), let e := NativeCopiedBoundary.parent q v away
      ((edges q).get e.id).weight < 4*(rad q p e.tail+rad q p v) →
      (LowOrHard q p e.tail → ((edges q).get e.id).weight < 2*rad q p v) →
      PaysAt q p ε (cap q p e.tail) e.tail ((edges q).get e.id).weight v) →
    OutputChecker.check (NativeBaseJobs.solve es s p ε ep compare) s = true := by
  intro q p short
  have guard : 1 ≤ p.guard := by norm_num [p,NativeRadialCompiler.parameters]
  have payments (v : Fin q.addresses.size) (away : v ≠ q.source) : let e := NativeCopiedBoundary.parent q v away
      PaysAt q p ε (cap q p e.tail) e.tail ((edges q).get e.id).weight v := by
    intro e
    by_cases large : 4*(rad q p e.tail+rad q p v) ≤ ((edges q).get e.id).weight
    · exact earlier_payment (cap_le_limit q p e.tail) (NativeBaseReentries.long q p ε (small.trans (by norm_num)) e.id e.tight large
        (fun soft => (NativeBaseReentries.paper_bounds q e.tail soft).1) (fun soft => (NativeBaseReentries.paper_bounds q v soft).2))
    by_cases early : LowOrHard q p e.tail ∧ 2*rad q p v ≤ ((edges q).get e.id).weight
    · exact low_edge q p ε small early.1 e.id e.edge e.tight early.2 (fun soft => (NativeBaseReentries.paper_bounds q v soft).2)
    · exact short v away (lt_of_not_ge large) (fun allowed => lt_of_not_ge (fun span => early ⟨allowed,span⟩))
  apply NativeStationOutput.checked compare (layout q p ε ep) (fun _ => 0)
    (fun v => (reached (ep := ep) compare guard small (fun a soft => (NativeBaseReentries.paper_bounds q a soft).1) payments v).map (fun st => st.toTimed.toStation))
    (fun _ _ _ => rfl)
  intro e w
  exact NativeBaseForest.installed (geometry q p) ε ep.le p.guard guard (fun a => a.role.index.val)
    (NativeCopiedBoundary.request e w) (NativeCopiedBoundary.request_generated e w)

end UndirectedSSSP.NativeBaseLowHosts
