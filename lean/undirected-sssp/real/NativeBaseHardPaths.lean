import NativeBaseTiming

/-! Tight hard prefixes in the ordinary geometric layout. The payers and
recipients are the actual one-slot jobs. The surrounding block geometry
can retain soft sites and bodies. -/

noncomputable section
namespace UndirectedSSSP.NativeBaseHardPaths

open scoped NNReal
open NativeGroupedSolve (Parameters geometry)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCopiedRows (Copy Registered)
open NativeCopiedBoundary (cache edges label Boundary Choice)
open NativeCopiedAdmission (Seen)
open NativeBaseTiming (layout inRoot)
open NativeOldRegistration (Demand base)
open OriginalOutput (Incident)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters} {ε : ℝ} {ep : 0 < ε}

abbrev hard (v : Fin n) : Copy n 1 := ⟨⟨v,.hard⟩,0⟩

abbrev Marked (q : mask.Quotient) (params : Parameters) (v : Fin q.addresses.size) :=
  ((cache q params).get v).hard = true

theorem start_marked (q : mask.Quotient) (params : Parameters) : Marked q params q.source := by
  unfold Marked
  rw [NativeRoles.table_read]
  exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
    params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard

theorem lower {v : Fin q.addresses.size} (x : Seen (layout q params ε ep) (hard v)) :
    (label q v : ℝ) ≤ x.record.1.key := by
  have low := NativeCopiedCalibration.seen_lower _ _ (label q) (NativeCopiedBoundary.metric q) x
  have atRole : (NativeRoles.baselines (geometry q params) (label q) (NativeCopiedBoundary.metric q)).baseline
      (hard v).role.index.val = (label q v : ℝ) := by
    unfold RoleBaselines.Model.baseline NativeRoles.baselines
    simp only [NativeRoles.Address.decode_index]
    rfl
  rwa [atRole] at low

theorem numbered {α : Type*} {op : α} {ops : List α} (present : op ∈ ops) :
    ∃ i, (op,i) ∈ ops.zipIdx := by
  obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp present
  exact ⟨j,List.mk_mem_zipIdx_iff_getElem?.mpr ((List.getElem?_eq_getElem bound).trans (congrArg some eq))⟩

theorem support_height (q : mask.Quotient) (params : Parameters) (ε : ℝ) (k : Nat)
    (op : NativeRoles.Operation (edges q)) :
    (NativeBaseForest.link (geometry q params) ε params.guard (.original k op)).height =
      ε*(((cache q params).get op.tail.site).radius + ((edges q).get op.id).weight +
        ((cache q params).get op.head.site).radius : ℝ≥0)/5 := by
  change ε*((NativeDelays.row _ _ _ _ _ _ _).support : ℝ)/5 = _
  rw [NativeDelays.row_support]

theorem hard_real {v : Fin q.addresses.size} (ok : Marked q params v) : NativeBaseJobs.real (cache q params) (hard v).role = true := by
  simp [NativeBaseJobs.real, NativeRoles.Role.real,NativeRoles.available,ok]

/-- Exact physical bank and exact clock on a hard-to-hard original
incidence. Its payment follows from the positive edge and the LCA of
the two recorded jobs. -/
theorem hard_step (compare : DecidableLE ℝ) (small : ε ≤ 1) (guard : 1 ≤ params.guard)
    {u v : Fin q.addresses.size} (hu : Marked q params u) (hv : Marked q params v) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v)
    (x : Seen (layout q params ε ep) (hard u)) (y : Seen (layout q params ε ep) (hard v))
    (read : x.record.2.direct (hard u) = some (label q u)) (clock : x.record.1.key ≤ (label q u : ℝ)) :
    y.record.2.direct (hard v) = some (label q v) ∧ y.record.1.key = (label q v : ℝ) := by
  let weights := edges q
  let sender : NativeRoles.Source q.addresses.size := ⟨.hard,.direct ⟨u,.hard⟩⟩
  let raw := NativeRoles.attach weights i u v edge sender ⟨.hard,.write .direct⟩
  let scalar := NativeRoles.attach weights i u v edge sender ⟨.hard,.scalar rfl⟩
  have available := NativeRoles.exterior_hard_source (cache q params) params.guard
    (y := v) (w := (weights.get i).weight) hu
  have generated := NativeRoles.exterior_hard_target (cache q params) params.guard i edge hv available
  obtain ⟨nr,rawIn⟩ := numbered generated.1
  obtain ⟨ns,scalarIn⟩ := numbered generated.2
  let rr : Registered weights 1 := ⟨nr,raw,0,0,0⟩
  let rs : Registered weights 1 := ⟨ns,scalar,0,0,0⟩
  let cont := fun a : Copy q.addresses.size 1 => a.role.index.val
  have rawReg := NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard cont (.original nr raw) rawIn
  have scalarReg := NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard cont (.original ns scalar) scalarIn
  have original : NativeCopiedReceipts.Callback (NativeBaseJobs.placed q params ε) rr x.record (label q u) :=
    .direct ⟨u,.hard⟩ rfl rfl x.address.symm read
  have offer : NativeCopiedReceipts.Callback (NativeBaseJobs.placed q params ε) rs x.record (label q u) :=
    .direct ⟨u,.hard⟩ rfl rfl x.address.symm read
  have ord := NativeBaseJobs.ordered q params ε (NativeBaseJobs.widths _ _ _ ep)
  have same : y.root = x.root := x.shared ord y (NativeBasePropagation.operation_root q params ε raw generated.1)
  have barrier := NativeBaseTiming.admitted_barrier (.original nr raw) rawIn x y rfl rfl same
  have value : (NativeBaseForest.link (geometry q params) ε params.guard (.original nr raw)).height =
      ε*((weights.get i).weight : ℝ)/5 := by
    rw [support_height]
    change ε*(((cache q params).get u).radius + (weights.get i).weight + ((cache q params).get v).radius : ℝ≥0)/5 = _
    rw [NativeDelays.hard_radius_zero _ _ hu,NativeDelays.hard_radius_zero _ _ hv,zero_add,add_zero]
  rw [value] at barrier
  have pos : 0 < (weights.get i).weight := by
    simpa only [weights,edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  have positive : 0 < ((weights.get i).weight : ℝ) := by exact_mod_cast pos
  have step : (label q u : ℝ) + (weights.get i).weight = (label q v : ℝ) := by exact_mod_cast tight
  have light := mul_le_mul_of_nonneg_right small positive.le
  have gap : x.record.1.key + ProxyCalendar.ObservedForest.barrier x.sample.reading.address
      (inRoot y x.root same).reading.address < (label q v : ℝ) := by linarith
  have earlier : NativeCopiedAdmission.Paid x y :=
    .same same (NativeBaseTiming.tree_nonnegative x) (gap.trans_le (lower y))
  have physical := NativeCopiedAdmission.read compare _ ord (NativeCopiedBoundary.potential q) x y rr original
    rawReg (lane := .direct) rfl tight earlier
  have diff : hard u ≠ hard v := by
    intro eq
    have e : u = v := congrArg Copy.site eq
    rw [e] at step
    linarith
  have deadline := NativeBaseTiming.scalar_deadline x y same diff rs rfl offer scalarReg (live := rfl) rfl
    (label q v : ℝ) gap.le (by
      change (label q u : ℝ) + (weights.get i).weight + 0 ≤ _
      simpa only [add_zero] using step.le)
  exact ⟨physical,le_antisymm deadline (lower y)⟩

/-- A positive tight quotient path whose vertices all have true hard marks.
The remaining vertices and the block size are unrestricted. -/
inductive Path (q : mask.Quotient) (params : Parameters) : Fin q.addresses.size → Prop where
  | source : Path q params q.source
  | step {u v} (prefixPath : Path q params u) (marked : Marked q params v) (i : Fin q.packed.size)
      (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
      (tight : label q u + ((edges q).get i).weight = label q v) : Path q params v

theorem Path.mark {v : Fin q.addresses.size} (path : Path q params v) : Marked q params v := by
  cases path with
  | source => exact start_marked q params
  | step _ ok _ _ _ => exact ok

/-- Every observation at the end of the prefix has its exact time and
reads the exact hard bank. The induction chooses its predecessor from
the source-rooted native execution. -/
theorem propagate (compare : DecidableLE ℝ) (small : ε ≤ 1) (guard : 1 ≤ params.guard)
    {v : Fin q.addresses.size} (path : Path q params v) (y : Seen (layout q params ε ep) (hard v)) :
    y.record.2.direct (hard v) = some (label q v) ∧ y.record.1.key = (label q v : ℝ) := by
  induction path with
  | source =>
    have value := (NativeCopiedReceipts.source_read compare (layout q params ε ep)).2 _ (y.sampled compare)
    have zero := (NativeCopiedBoundary.potential q).source
    rw [zero,NNReal.coe_zero]
    refine ⟨value,le_antisymm (NativeBaseTiming.source_key y) ?_⟩
    have order := lower y
    rwa [zero,NNReal.coe_zero] at order
  | @step u v before marked i edge tight ih =>
    obtain ⟨x⟩ := NativeBasePropagation.observed q params ε ep (hard u) (hard_real before.mark)
    obtain ⟨previous,onTime⟩ := ih x
    exact hard_step compare small guard before.mark marked i edge tight x y previous onTime.le

theorem price_of_path (compare : DecidableLE ℝ) (small : ε ≤ 1) (guard : 1 ≤ params.guard)
    (e : Boundary q params) (w : Choice e) (path : Path q params e.pred.tail) :
    NativeBasePropagation.price ε ep e w = some (label q e.pred.tail) := by
  obtain ⟨src,eligible⟩ := w
  have eq : src = ⟨.hard,.direct ⟨e.pred.tail,.hard⟩⟩ := by
    simp only [NativeRoles.externalSources,path.mark,ite_true,List.mem_singleton] at eligible
    exact eligible
  subst src
  exact (propagate (ep := ep) compare small guard path (NativeBasePropagation.firing ε ep e ⟨_,eligible⟩)).1

/-- Checking all original numbered output edges now needs physical
prices only at boundary tails lying beyond the wholly hard prefixes. -/
theorem finish_checked (compare : DecidableLE ℝ) (q : mask.Quotient) (params : Parameters) (ε : ℝ)
    (ep : 0 < ε) (small : ε ≤ 1) (guard : 1 ≤ params.guard) (choose : (e : Boundary q params) → Choice e)
    (remaining : ∀ e, ¬ Path q params e.pred.tail →
      NativeBasePropagation.price ε ep e (choose e) = some (label q e.pred.tail)) :
    OutputChecker.check (NativeCopiedSolve.finish compare (layout q params ε ep)) s = true := by
  apply NativeBasePropagation.finish_checked compare q params ε ep guard choose
  intro e _
  by_cases hardPrefix : Path q params e.pred.tail
  · exact price_of_path compare small guard e (choose e) hardPrefix
  · exact remaining e hardPrefix

/-- If every boundary tail is reached by a hard prefix, the geometric
solver is correct directly on the numbered input. Terminal subtrees in
one soft body need only their genuine exterior entry. -/
theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (ε : ℝ)
    (ep : 0 < ε) (small : ε ≤ 1) (guard : 1 ≤ params.guard) (compare : DecidableLE ℝ) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    (∀ e : Boundary q params, Path q params e.pred.tail) →
      OutputChecker.check (NativeBaseJobs.solve es s params ε ep compare) s = true := by
  intro q paths
  let choose := fun e : Boundary q params => (⟨⟨.hard,.direct ⟨e.pred.tail,.hard⟩⟩,
    NativeRoles.exterior_hard_source (cache q params) params.guard (paths e).mark⟩ : Choice e)
  exact finish_checked compare q params ε ep small guard choose (fun e h => (h (paths e)).elim)

theorem path_of_all_marked (q : mask.Quotient) (params : Parameters) (marked : ∀ v, Marked q params v)
    (v : Fin q.addresses.size) : Path q params v := by
  have wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) (label q))
  induction v using wf.induction with
  | h v ih =>
    by_cases src : v = q.source
    · exact src ▸ Path.source
    · let p := NativeCopiedBoundary.parent q v src
      have pos : 0 < ((edges q).get p.id).weight := by
        simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q p.id
      have below : label q p.tail < label q v := p.tight ▸ lt_add_of_pos_right _ pos
      exact .step (ih p.tail below) (marked v) p.id p.edge p.tight

end UndirectedSSSP.NativeBaseHardPaths
