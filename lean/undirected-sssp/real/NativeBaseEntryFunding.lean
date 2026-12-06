import NativeBaseLowHosts
import NativeBaseLastEntry
import NativeExteriorPrices

/-! The true grant computed by guarded hardening pays the native I
entry on a weak ascending exterior incidence. This uses the original
edge, the surviving body partition and the stored A envelope. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeBaseEntryFunding
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedBoundary (cache edges label)
open NativeBaseReentries (rad width)
open NativeBaseLowHosts (cap LowOrHard)
open NativeBasePassive (key entry)
open NativeBaseLastEntry (Pays)
open OriginalOutput (Incident)
open NativeOldRegistration (base)
open NativeBaseJobs (F)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {p : Parameters} {ε : ℝ}

abbrev grant (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : ℝ := ((geometry q p).budget.get v : ℝ)

/-- The old root can pay this amount either from the actual edge
support or from its contracted DFS comparison at the stated fee. -/
def Within (q : mask.Quotient) (p : Parameters) (ε : ℝ) (u : Fin q.addresses.size) (w : ℝ≥0) (v : Fin q.addresses.size)
    (budget : ℝ) : Prop := width q p ε u w v ≤ budget ∨
  NativeOldRegistration.test budget ((F q p ε).location (NativeBaseReentries.station q p u) 0)
    ((F q p ε).location (base (entry v).role) 0) = true

private theorem covered {u v : Fin q.addresses.size} {w : ℝ≥0} {time amount : ℝ} (nn : 0 ≤ amount)
    (available : Within q p ε u w v amount) (room : time + amount ≤ key q p (entry v)) : Pays q p ε time u w v := by
  rcases available with full | test
  · exact .inl ((add_le_add (le_refl time) full).trans room)
  · exact .inr ⟨amount,nn,room,test⟩

theorem entry_price (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) :
    key q p (entry v) = (label q v : ℝ) - rad q p v + ((cache q p).get v).envelope.a.eval/4 :=
  NativeBasePassive.static_key q p _ (by intro h; cases h)

/-- A short original edge is still a guarded candidate after the second
radius pass. In the direction of the old rank its head receives at
least 64 times the tail's new radius. -/
theorem guarded_grant {N M K : Nat} {z : Fin N} {input : OriginalMarks.Original N M}
    (prep : OriginalMarks.Prepared input z K) (pos : ∀ i, 0 < (input i).cost) (hk : 0 < K)
    (d : Nat) (hd : 0<d) (G A mult : ℝ≥0) (H : ℝ) (scale : ℝ≥0 → ℝ≥0)
    (ratio : ∀ a, (scale a : ℝ) = (a : ℝ)/(2*H)) (large : (2:ℝ) ≤ G)
    {x y : Fin N} {i : Fin M} {w : ℝ≥0} (edge : Incident (NativeSelectedPaths.graph input) i x w y) :
    let g := HardeningPipeline.geometry prep pos hk d hd G A mult scale
    let old := g.stage.old.label
    let r := g.stage.radii.label
    let I := NativeGrouping.hardeningInput (HardeningPipeline.edges input) old K d hd G A mult H
    I.Constants → (w:ℝ) < 4*((r x:ℝ)+r y) →
    g.stage.hard.get x = false → g.stage.hard.get y = false → NativeGrouping.before old x y = true →
    (∀ j, g.owner.get x=some j → g.owner.get y≠some j) →
    64*(r x:ℝ) ≤ (g.budget.get y:ℝ) ∧ (g.budget.get y:ℝ) ≤ (r y:ℝ)/H := by
  intro g old r I constants short hx hy ascending apart
  let Q := HardeningPipeline.marked old (OriginalMarks.selected prep)
  obtain ⟨j,fromBody⟩ := NativeGeometryWords.owner_of_soft prep pos hk d hd G A mult H scale x hx
  have off : NativeGrouping.number old y ∉ I.body Q (NativeGrouping.number old x) := by
    intro mem
    exact apart j fromBody ((HardeningPipeline.geometry_body prep pos hk d hd G A mult H scale x y j fromBody).mpr mem)
  have candidate : RealGroupingGuard.Candidate I.oldPrice I.G (NativeGrouping.number old x) w (NativeGrouping.number old y) := by
    unfold RealGroupingGuard.Candidate
    rw [NativeGrouping.oldPrice_number,NativeGrouping.oldPrice_number]
    refine ⟨NativeGeometryWords.old_pos prep pos hk d hd G A mult H scale x hx,
      NativeGeometryWords.old_pos prep pos hk d hd G A mult H scale y hy,?_⟩
    let top := max (old x:ℝ) (old y:ℝ)
    have rx : (r x:ℝ) ≤ top := (show (r x:ℝ) ≤ (old x:ℝ) from
      NativeGeometryWords.radius_le_old prep pos hk d hd G A mult H scale x).trans (le_max_left _ _)
    have ry : (r y:ℝ) ≤ top := (show (r y:ℝ) ≤ (old y:ℝ) from
      NativeGeometryWords.radius_le_old prep pos hk d hd G A mult H scale y).trans (le_max_right _ _)
    have multTop := mul_le_mul_of_nonneg_right large ((r x).coe_nonneg.trans rx)
    change (w:ℝ) ≤ 4*(G:ℝ)*top
    rw [mul_assoc]
    linarith only [short,rx,ry,multTop]
  exact HardeningPipeline.crossing_budget prep pos hk d hd G A mult H scale ratio x y w
    (NativeGeometryWords.arc_of_incidence edge) constants candidate hx hy ascending off

theorem native_grant (q : mask.Quotient) {u v : Fin q.addresses.size} {i : Fin q.packed.size} {w : ℝ≥0}
    (edge : Incident (OriginalRows.graph (edges q)) i u w v) :
    let p := NativeRadialCompiler.parameters q.addresses.size
    (w:ℝ) < 4*(rad q p u + rad q p v) → ((cache q p).get u).hard = false → ((cache q p).get v).hard = false →
    NativeGrouping.before (geometry q p).stage.old.label u v = true →
    (∀ j, (geometry q p).owner.get u = some j → (geometry q p).owner.get v ≠ some j) →
    64*rad q p u ≤ grant q p v ∧ grant q p v ≤ rad q p v/1048576 := by
  intro p short hx hy ascending apart
  simp only [rad,cache,NativeRoles.table_read] at short hx hy ⊢
  exact guarded_grant (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q) p.blockPositive p.half p.halfPositive
    p.candidate p.comparable p.guard 1048576 p.floor (by intro t; simp [p,NativeRadialCompiler.parameters]; norm_num)
    (by norm_num [p,NativeRadialCompiler.parameters]) edge (NativeRadialCompiler.guard_constants q) short hx hy ascending apart

theorem envelope (q : mask.Quotient) (v : Fin q.addresses.size) :
    let p := NativeRadialCompiler.parameters q.addresses.size
    ∀ j : Fin (geometry q p).bodyCount, (geometry q p).owner.get v = some j → grant q p v ≤ ((cache q p).get v).envelope.a.eval := by
  intro p j owned
  exact (NativeShellBudgets.geometry_envelope_bounds (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
    p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard 1048576 p.floor
    (by intro u; simp [p,NativeRadialCompiler.parameters]; norm_num) (by norm_num) v
    (NativeRadialCompiler.guard_constants q) j owned).1

private theorem caps (q : mask.Quotient) (v : Fin q.addresses.size) :
    let p := NativeRadialCompiler.parameters q.addresses.size
    cap q p v ≤ (label q v:ℝ) + 2*rad q p v := by
  intro p
  exact (NativeBaseLowHosts.cap_le_limit q p v).trans (NativeBaseReentries.limit_upper q p v (fun soft => (NativeBaseReentries.paper_bounds q v soft).1))

private theorem radii {u v : Fin q.addresses.size} {i : Fin q.packed.size} {w : ℝ≥0}
    (edge : Incident (OriginalRows.graph (edges q)) i u w v) : rad q p u ≤ rad q p v+w := by
  have near := NativeShortestDependencies.radius_le_of_edge (geometry q p) edge
  simp only [rad,cache,NativeRoles.table_read]
  exact_mod_cast near

/-- The grant buys the full original support or the true smaller
contracted order. The sender can be any previously retired H bank. -/
theorem ascent (q : mask.Quotient) (ε : ℝ) {u v : Fin q.addresses.size} {i : Fin q.packed.size} {w : ℝ≥0}
    (edge : Incident (OriginalRows.graph (edges q)) i u w v) (tight : label q u+w=label q v) :
    let p := NativeRadialCompiler.parameters q.addresses.size
    ∀ j : Fin (geometry q p).bodyCount, (geometry q p).owner.get v = some j → (geometry q p).owner.get u ≠ some j →
    ((cache q p).get u).hard = false → (w:ℝ) < 4*(rad q p u+rad q p v) →
    NativeGrouping.before (geometry q p).stage.old.label u v = true →
    Within q p ε u w v (grant q p v/16) → Pays q p ε (cap q p u) u w v := by
  intro p j owned outside soft short order fee
  have apart (k : Fin (geometry q p).bodyCount) (first : (geometry q p).owner.get u=some k) :
      (geometry q p).owner.get v ≠ some k := by
    intro second
    have eq := Option.some.inj (owned.symm.trans second)
    exact outside (eq ▸ first)
  have receive := (native_grant q edge short soft (NativeBaseLastEntry.body (q := q) (p := p) owned).1 order apart).1
  have nn := ((geometry q p).budget.get v).coe_nonneg
  have allowed := NativeExteriorPrices.ascent (radii (q := q) (p := p) edge.reverse) receive nn (caps q u) (le_refl (grant q p v/16))
  have realStep : (label q u:ℝ)+(w:ℝ)=(label q v:ℝ) := by exact_mod_cast tight
  rw [realStep] at allowed
  apply covered (by linarith only [nn]) fee
  rw [entry_price]
  linarith only [allowed,envelope q v j owned,nn]

/-- A large original edge funds the native receipt in either old-rank
direction. For a low or hard donor, twice the head radius suffices. -/
theorem span (q : mask.Quotient) (ε : ℝ) (small : ε ≤ 1/32) {u v : Fin q.addresses.size} {i : Fin q.packed.size} {w : ℝ≥0}
    (edge : Incident (OriginalRows.graph (edges q)) i u w v) (tight : label q u+w=label q v) :
    let p := NativeRadialCompiler.parameters q.addresses.size
    ∀ j : Fin (geometry q p).bodyCount, (geometry q p).owner.get v = some j →
    (4*(rad q p u+rad q p v) ≤ (w:ℝ) ∨ LowOrHard q p u ∧ 2*rad q p v ≤ (w:ℝ)) → Pays q p ε (cap q p u) u w v := by
  intro p j owned scale
  apply Or.inl
  rw [entry_price]
  have room := envelope q v j owned
  have nn := ((geometry q p).budget.get v).coe_nonneg
  have nonneg : 0 ≤ ((cache q p).get v).envelope.a.eval := nn.trans room
  have tightR : (label q u:ℝ)+(w:ℝ)=label q v := by exact_mod_cast tight
  have ux := ((cache q p).get u).radius.coe_nonneg
  have vy := ((cache q p).get v).radius.coe_nonneg
  have scaled := mul_le_mul_of_nonneg_right small (add_nonneg (add_nonneg ux w.coe_nonneg) vy)
  change cap q p u + ε*((((cache q p).get u).radius + w + ((cache q p).get v).radius : ℝ≥0):ℝ)/5 ≤ _
  simp only [NNReal.coe_add]
  rcases scale with long | ⟨mode,head⟩
  · linarith only [caps q u,ux,vy,w.coe_nonneg,tightR,scaled,long,nonneg]
  · linarith only [NativeBaseLowHosts.lower_cap q p u mode,radii (q := q) (p := p) edge,ux,vy,w.coe_nonneg,tightR,scaled,head,nonneg]

end UndirectedSSSP.NativeBaseEntryFunding
