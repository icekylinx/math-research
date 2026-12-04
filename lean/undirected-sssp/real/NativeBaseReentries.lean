import NativeBaseHigh
import NativeStationOutput
import NativeCopiedFirstWriters

/-! Induction on the actual input parent edges of the ordinary geometric
forest. Each edge may enter, leave or stay within a soft body. A true H
terminal clone can continue through any subsequent original edge in
the same induction as a direct hard or H donor. -/

noncomputable section
namespace UndirectedSSSP.NativeBaseReentries

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedReceipts (compiled Callback)
open NativeCopiedRows (Copy Registered)
open NativeCopiedBoundary (cache edges label)
open NativeCopiedAdmission (Seen jobs)
open NativeBaseJobs (placed F)
open NativeBaseTiming (layout inRoot)
open NativeStationRows (Flavor)
open NativeStationOutput (Station)
open NativeOldRegistration (base Demand)
open ProxyCalendar.ObservedForest (barrier)
open NativeRoles (Address Role)
open NativeBasePassive (lateClone)
open NativeBaseSoftClocks (late)
open OriginalOutput (Incident)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters} {ε : ℝ} {ep : 0 < ε}

abbrev station (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) := NativeBasePropagation.station (cache q p) v
abbrev rad (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : ℝ := ((cache q p).get v).radius

def limit (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : ℝ :=
  (label q v : ℝ) + (NativeRoles.phase (cache q p) (station q p v)).offset

def floor (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : ℝ :=
  if ((cache q p).get v).hard then (label q v : ℝ) else
    min (NativeBasePassive.key q p (lateClone v)) ((label q v : ℝ) - rad q p v)

abbrev width (q : mask.Quotient) (p : Parameters) (ε : ℝ) (u : Fin q.addresses.size) (w : ℝ≥0) (v : Fin q.addresses.size) :=
  ε*(((cache q p).get u).radius + w + ((cache q p).get v).radius : ℝ≥0)/5

/-- A parent edge may pay either its full support width or the actual
contracted DFS comparison at a smaller fee, including a zero fee. -/
def PaysAt (q : mask.Quotient) (p : Parameters) (ε tick : ℝ) (u : Fin q.addresses.size) (w : ℝ≥0) (v : Fin q.addresses.size) : Prop :=
  tick + width q p ε u w v < floor q p v ∨
    ∃ δ : ℝ, 0 ≤ δ ∧ tick + δ < floor q p v ∧
      NativeOldRegistration.test δ ((F q p ε).location (station q p u) 0) ((F q p ε).location (station q p v) 0) = true

abbrev Pays (q : mask.Quotient) (p : Parameters) (ε : ℝ) (u : Fin q.addresses.size) (w : ℝ≥0) (v : Fin q.addresses.size) :=
  PaysAt q p ε (limit q p u) u w v

private theorem role {f : Flavor} {v : Fin q.addresses.size} (ok : f.valid (cache q params) v) :
    (f.handle v (0 : Fin 1)).role = station q params v := by
  cases f <;> simp [Flavor.valid] at ok <;> simp [Flavor.clock,station,NativeBasePropagation.station,ok]

private theorem aliases (f : Flavor) (v : Fin q.addresses.size) :
    base (f.cell v (0 : Fin 1)).role = (f.handle v (0 : Fin 1)).role := by cases f <;> rfl

private theorem active_base (f : Flavor) (v : Fin q.addresses.size) :
    base (f.handle v (0 : Fin 1)).role = (f.handle v (0 : Fin 1)).role := by cases f <;> rfl

private theorem available {f : Flavor} {v : Fin q.addresses.size} (ok : f.valid (cache q params) v) :
    NativeBaseJobs.real (cache q params) (f.handle v (0 : Fin 1)).role = true := by
  cases f <;> simp [Flavor.valid] at ok <;> simp [NativeBaseJobs.real,Flavor.clock,NativeRoles.Role.real,NativeRoles.available,ok]

private theorem raw_ports (q : mask.Quotient) (p : Parameters) (ε : ℝ) (ep : 0 < ε) :
    NativeCopiedFirstWriters.Ports (layout q p ε ep) := by
  constructor <;> intro job mem <;> rw [NativeBaseJobs.job_ports _ _ _ _ mem]
  · intro _; rfl
  · exact NativeCopiedRows.adjust_order _ _

private theorem inRoster {v : Fin q.addresses.size} (f : Flavor) (ok : f.valid (cache q params) v) :
    f.cell v 0 ∈ (compiled (layout q params ε ep)).tickets := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨_,f.listed _ ok,List.mem_map.mpr ⟨0,List.mem_finRange _,rfl⟩⟩,rfl⟩

private theorem below {v : Fin q.addresses.size} {f : Flavor} (ok : f.valid (cache q params) v)
    (event : Seen (layout q params ε ep) (f.handle v 0)) : floor q params v ≤ event.record.1.key := by
  have arm := (NativeRoles.host_sound (geometry q params) v).2
  have via := (NativeCopiedBoundary.metric q v).2 _ ((NativeCopiedBoundary.metric q (NativeBaseSoftClocks.host q params v)).1.append arm)
  have dist : (label q v : ℝ) ≤ (label q (NativeBaseSoftClocks.host q params v) : ℝ) + rad q params v := by exact_mod_cast via
  have beta := NativeDelays.cached_beta_nonneg (geometry q params) v
  cases f with
  | hard =>
    have pin : ((cache q params).get v).hard = true := ok
    simpa [floor,pin] using NativeBaseHardPaths.lower event
  | directH | terminalH =>
    have pin : ((cache q params).get v).hard = false := ok
    simp only [floor,pin,Bool.false_eq_true,ite_false]
    refine (min_le_right _ _).trans ?_
    have lower := NativeBaseSoftClocks.late_lower event
    linarith

private theorem floor_limit (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size) : floor q p v ≤ limit q p v := by
  cases hard : ((cache q p).get v).hard with
  | true => simp [floor,limit,station,NativeBasePropagation.station,hard,NativeRoles.phase,PhysicalBusiness.Phase.offset]
  | false =>
    simp only [floor,hard,Bool.false_eq_true,ite_false]
    apply (min_le_right _ _).trans
    change (label q v : ℝ) - rad q p v ≤ (label q v : ℝ) + _
    have eq : (NativeRoles.phase (cache q p) (station q p v)).offset = rad q p v + 16*((cache q p).get v).envelope.beta := by
      simp [station,NativeBasePropagation.station,hard,NativeRoles.phase,PhysicalBusiness.Phase.offset,rad]
    rw [eq]
    linarith [((cache q p).get v).radius.coe_nonneg,NativeDelays.cached_beta_nonneg (geometry q p) v]

structure Timed (q : mask.Quotient) (p : Parameters) (ε : ℝ) (ep : 0 < ε) (v : Fin q.addresses.size)
    extends Station (layout q p ε ep) (fun _ => 0) v where
  deadline : event.record.1.key ≤ limit q p v

/-- One true input predecessor funds both the actual physical slot and
its next native scalar. An interior clone uses the passive first-writer
proof at the H clock, even if another row previously tried to retire it. -/
theorem step_at (compare : DecidableLE ℝ) (guard : 1 ≤ params.guard) {u v : Fin q.addresses.size}
    (before : Station (layout q params ε ep) (fun _ => 0) u)
    (time : ℝ) (tick : before.event.record.1.key ≤ time) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v) (pays : PaysAt q params ε time u ((edges q).get i).weight v)
    (caps : ((cache q params).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q params) v) :
    Nonempty (Timed q params ε ep v) := by
  let L := layout q params ε ep
  let f := before.donor
  let x := before.event
  let dest := NativeStationRows.next (cache q params) u v
  let raw := f.command i edge ⟨dest.ticket,.write dest.lane⟩
  let scalar := f.command i edge ⟨dest.clock,.scalar dest.real⟩
  have good : dest.valid (cache q params) v := NativeStationRows.next_valid (cache q params) u v
  have commands := NativeStationRows.generated (cache q params) params.guard f before.valid i edge
  obtain ⟨k,packet⟩ := NativeBaseHardPaths.numbered commands.1
  obtain ⟨j,sent⟩ := NativeBaseHardPaths.numbered commands.2
  let rawRow : Registered (edges q) 1 := ⟨k,raw,0,0,0⟩
  let clockRow : Registered (edges q) 1 := ⟨j,scalar,0,0,0⟩
  let d := Demand.original k raw
  let admin := fun a : Copy q.addresses.size 1 => a.role.index.val
  have rawIn := NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard admin d packet
  have clockIn := NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard admin (.original j scalar) sent
  have rawFrom : Callback L.placement rawRow x.record (label q u) :=
    f.callback i edge _ L.placement k 0 0 x.record _ rfl x.address before.price
  have clockFrom : Callback L.placement clockRow x.record (label q u) :=
    f.callback i edge _ L.placement j 0 0 x.record _ rfl x.address before.price
  obtain ⟨y⟩ := NativeBasePropagation.observed q params ε ep (dest.handle v 0) (available good)
  have same := NativeBasePassive.unique y.opened x.opened
  have member := NativeBaseTiming.root_member x
  have home : (placed q params ε).root (dest.handle v 0) = x.root.job.id :=
    y.home.symm.trans (congrArg (fun r => r.job.id) same)
  have first := NativeBaseJobs.address_inverse _ _ _ _ member _ _ (NativeBaseTiming.assigned x x.root rfl)
  change x.root.job.location.address (f.handle u 0) = x.sample.reading.address at first
  have last := NativeBaseJobs.address_inverse _ _ _ _ member _ _ (NativeBaseTiming.assigned (ep := ep) y x.root same)
  have headBase : base (dest.handle v (0 : Fin 1)).role = d.head := by
    change base (dest.handle v (0 : Fin 1)).role = base (dest.cell v (0 : Fin 1)).role
    exact (active_base dest v).trans (aliases dest v).symm
  have tailBase : base (f.handle u (0 : Fin 1)).role = d.tail := by
    change base (f.handle u (0 : Fin 1)).role = base ⟨u,(f.source u).role⟩
    cases f <;> rfl
  have pointer : x.record.1.key + barrier (x.root.job.location.address (f.handle u 0))
      (x.root.job.location.address (dest.handle v 0)) < floor q params v := by
    rcases pays with support | ⟨δ,nonneg,margin,passed⟩
    · have paid := NativeBaseTiming.pointer_barrier member d packet (f.handle u 0) (dest.handle v 0)
        tailBase headBase x.home.symm home
      rw [NativeBaseHardPaths.support_height] at paid
      exact (add_le_add tick paid).trans_lt support
    · have test := NativeBaseJobs.clock_test _ _ _ _ member (f.handle u 0) (dest.handle v 0) x.home.symm home δ
      rw [active_base,active_base,role before.valid,role good] at test
      have paid := (NativeOldRegistration.localTest_barrier nonneg _ _).mp (test.trans passed)
      exact (add_le_add tick paid).trans_lt margin
  have gap := pointer
  rw [first,last] at gap
  have beforeY : NativeCopiedAdmission.Paid x y := .same same (NativeBaseTiming.tree_nonnegative x) (gap.trans_le (below good y))
  have different : u ≠ v := by
    have weight : 0 < ((edges q).get i).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
    exact fun eq => (ne_of_lt (lt_add_of_pos_right (label q u) weight)) (tight.trans (congrArg (label q) eq.symm)).symm
  have distinct : f.handle u (0 : Fin 1) ≠ dest.handle v (0 : Fin 1) := fun eq => different (congrArg Copy.site eq)
  have value : (label q u : ℝ) + ((edges q).get i).weight + (NativeRoles.phase (cache q params) ⟨v,dest.clock⟩).offset = limit q params v := by
    rw [←NNReal.coe_add,tight]
    exact congrArg (fun a => (label q v : ℝ) + (NativeRoles.phase (cache q params) a).offset) (role good)
  have deadline := NativeBaseTiming.scalar_deadline x y same distinct clockRow rfl clockFrom clockIn rfl
    (limit q params v) (gap.le.trans (floor_limit q params v)) value.le
  refine ⟨⟨⟨dest,good,y,?_⟩,deadline⟩⟩
  have ordinary := NativeCopiedAdmission.read compare L (NativeBaseJobs.ordered _ _ _ _) (NativeCopiedBoundary.potential q)
    x y rawRow rawFrom rawIn (lane := dest.lane) rfl tight beforeY
  by_cases clone : dest = .terminalH
  · have equal : base (dest.cell v (0 : Fin 1)).role = base (dest.handle v (0 : Fin 1)).role :=
      (aliases dest v).trans (active_base dest v).symm
    have ticketHome : (placed q params ε).root (dest.cell v 0) = x.root.job.id := by
      change ((F q params ε).location (base (dest.cell v (0 : Fin 1)).role) 0).tree = _
      rw [equal]; exact home
    have ptr := (NativeBaseJobs.address_eq_base _ _ _ _ member _ _ ticketHome home).mpr equal
    have ports := NativeBaseJobs.job_ports _ _ _ _ member
    have payment : NativeCopiedFirstWriters.Payment x (dest.cell v 0) := by
      apply NativeCopiedFirstWriters.Payment.localEntry ticketHome
      · rw [ports]
        change x.sample.reading.address ≠ x.root.job.location.address (dest.cell v 0)
        rw [←first]
        intro eq
        exact different (congrArg Address.site ((NativeBaseJobs.address_eq_base _ _ _ _ member _ _ x.home.symm ticketHome).mp eq))
      · rw [ports]
        change x.record.1.key + barrier x.sample.reading.address (x.root.job.location.address (dest.cell v 0)) ≤
          NativeBasePassive.key q params (dest.cell v 0)
        rw [←first,ptr]
        apply pointer.le.trans
        have soft : ((cache q params).get v).hard = false := by simpa [Flavor.valid,clone] using good
        rw [clone]
        simp only [floor,soft,Bool.false_eq_true,ite_false]
        exact min_le_left _ _
    have written := rawFrom.written rawIn (order := dest.lane) rfl
    change DirectReceipts.Written (compiled L) x.record (dest.cell v 0) dest.lane (label q u + ((edges q).get i).weight) at written
    rw [tight,show dest.lane = .receipt from clone ▸ rfl] at written
    have due_of (z : Flavor) (eq : z = .terminalH) (h : z.valid (cache q params) v) (o : Seen L (z.handle v 0)) :
        NativePassiveReceipts.admits o.root.job.location o.sample (z.cell v 0) (label q v) := by
      subst z
      exact NativeBasePassive.late_admitted o (caps h)
    have retired := NativeCopiedFirstWriters.retired L (NativeBaseJobs.ordered _ _ _ _) (raw_ports q params ε ep) x
      (dest.cell v 0) (inRoster dest good) written payment y.root y.opened y.sample y.archived (due_of dest clone good y)
    have form (z : Flavor) (eq : z = .terminalH) (b : PhysicalBusiness.Body (Copy q.addresses.size 1)) :
        z.read b v 0 = b.bank.done (z.cell v 0) := by subst z; rfl
    exact (form dest clone _).trans retired
  · have form (z : Flavor) (eq : z ≠ .terminalH) (b : PhysicalBusiness.Body (Copy q.addresses.size 1)) :
        z.read b v 0 = ExteriorWrites.slot b z.lane (z.cell v 0) := by cases z <;> first | rfl | contradiction
    exact (form dest clone _).trans ordinary

theorem step (compare : DecidableLE ℝ) (guard : 1 ≤ params.guard) {u v : Fin q.addresses.size}
    (before : Timed q params ε ep u) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v) (pays : Pays q params ε u ((edges q).get i).weight v)
    (caps : ((cache q params).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q params) v) :
    Nonempty (Timed q params ε ep v) :=
  step_at compare guard before.toStation _ before.deadline i edge tight pays caps

/-- The complete shortest-path tree uses its genuine numbered parent
at every vertex. The only remaining checks refer to single static
input edges and the cached geometric envelope at a soft site. -/
theorem reached (compare : DecidableLE ℝ) (guard : 1 ≤ params.guard)
    (caps : ∀ v, ((cache q params).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q params) v)
    (payments : ∀ v (away : v ≠ q.source), let e := NativeCopiedBoundary.parent q v away
      Pays q params ε e.tail ((edges q).get e.id).weight v) (v : Fin q.addresses.size) :
    Nonempty (Timed q params ε ep v) := by
  let wf := Finite.wellFounded_of_trans_of_irrefl (InvImage (· < ·) (label q))
  induction v using wf.induction with
  | h v prior =>
    by_cases src : v = q.source
    · subst v
      have hard := NativeBaseHardPaths.start_marked q params
      obtain ⟨x⟩ := NativeBasePropagation.observed q params ε ep (Flavor.hard.handle q.source 0) (NativeBaseHardPaths.hard_real hard)
      have zero := (NativeCopiedBoundary.potential q).source
      have read := (NativeCopiedReceipts.source_read compare (layout q params ε ep)).2 _ (x.sampled compare)
      have lower := NativeBaseTiming.source_key (ep := ep) x
      have sourceHard : ((cache q params).get q.source).hard = true := hard
      refine ⟨⟨⟨.hard,hard,x,read.trans (congrArg some zero.symm)⟩,?_⟩⟩
      simpa only [limit,station,NativeBasePropagation.station,sourceHard,ite_true,NativeRoles.phase,PhysicalBusiness.Phase.offset,
        zero,NNReal.coe_zero,add_zero] using lower
    · let e := NativeCopiedBoundary.parent q v src
      have weight : 0 < ((edges q).get e.id).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q e.id
      have less := (lt_add_of_pos_right (label q e.tail) weight).trans_eq e.tight
      obtain ⟨old⟩ := prior e.tail less
      exact step compare guard old e.id e.edge e.tight (payments v src) (caps v)

theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (p : Parameters) (ε : ℝ) (ep : 0 < ε)
    (compare : DecidableLE ℝ) (guard : 1 ≤ p.guard) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    (∀ v, ((cache q p).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) v) →
    (∀ v (away : v ≠ q.source), let e := NativeCopiedBoundary.parent q v away
      Pays q p ε e.tail ((edges q).get e.id).weight v) →
    OutputChecker.check (NativeBaseJobs.solve es s p ε ep compare) s = true := by
  intro q caps payments
  apply NativeStationOutput.checked compare (layout q p ε ep) (fun _ => 0)
    (fun v => (reached (ep := ep) compare guard caps payments v).map Timed.toStation) (fun _ _ _ => rfl)
  intro e w
  exact NativeBaseForest.installed (geometry q p) ε ep.le p.guard guard (fun a => a.role.index.val)
    (NativeCopiedBoundary.request e w) (NativeCopiedBoundary.request_generated e w)

/-- The real cached passive envelope dominates the input site's
nonnegative native budget, and all soft cap assumptions are supplied
by the paper's hardening parameters. -/
theorem paper_bounds (q : mask.Quotient) (v : Fin q.addresses.size) :
    let p := NativeRadialCompiler.parameters q.addresses.size
    ((cache q p).get v).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) v ∧
      0 ≤ ((cache q p).get v).envelope.a.eval := by
  intro p soft
  have stage := soft
  rw [NativeRoles.table_read] at stage
  obtain ⟨j,owned⟩ := NativeGeometryWords.owner_of_soft (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
    p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard p.envelopeDenominator p.floor v stage
  have all := NativeShellBudgets.geometry_envelope_bounds (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q)
    p.blockPositive p.half p.halfPositive p.candidate p.comparable p.guard 1048576 p.floor
    (by intro u; simp [p,NativeRadialCompiler.parameters]; norm_num) (by norm_num) v
    (NativeRadialCompiler.guard_constants q) j owned
  exact ⟨NativeBaseHigh.paper_caps q v j owned,((geometry q p).budget.get v).coe_nonneg.trans all.1⟩

private theorem limit_upper (q : mask.Quotient) (p : Parameters) (u : Fin q.addresses.size)
    (caps : ((cache q p).get u).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) u) :
    limit q p u ≤ (label q u : ℝ) + 2*rad q p u := by
  have nonneg : 0 ≤ rad q p u := ((cache q p).get u).radius.coe_nonneg
  cases bit : ((cache q p).get u).hard with
  | true =>
    have exact : limit q p u = (label q u : ℝ) := by
      simp [limit,station,NativeBasePropagation.station,bit,NativeRoles.phase,PhysicalBusiness.Phase.offset]
    rw [exact]; linarith
  | false =>
    have exact : limit q p u = (label q u : ℝ) + (rad q p u + 16*((cache q p).get u).envelope.beta) := by
      simp [limit,station,NativeBasePropagation.station,bit,NativeRoles.phase,PhysicalBusiness.Phase.offset,rad]
    rw [exact]
    have small := (caps bit).beta
    change ((cache q p).get u).envelope.beta ≤ 2*rad q p u/1048576 at small
    linarith

private theorem floor_lower (q : mask.Quotient) (p : Parameters) (v : Fin q.addresses.size)
    (nonneg : ((cache q p).get v).hard = false → 0 ≤ ((cache q p).get v).envelope.a.eval) :
    (label q v : ℝ) - rad q p v ≤ floor q p v := by
  cases bit : ((cache q p).get v).hard with
  | true => simp [floor,bit,rad]
  | false =>
    simp only [floor,bit,Bool.false_eq_true,ite_false]
    apply le_min _ le_rfl
    rw [NativeBasePassive.static_key _ _ _ (by intro h; cases h)]
    change (label q v : ℝ)-rad q p v ≤ (label q v : ℝ)-rad q p v+((cache q p).get v).envelope.a.eval/4
    linarith [nonneg bit]

/-- A long tight original edge pays the actual native root for every
hard/H donor and every next-bank case, even on repeated body entries. -/
theorem long (q : mask.Quotient) (p : Parameters) (ε : ℝ) (small : ε ≤ 1) {u v : Fin q.addresses.size}
    (i : Fin q.packed.size) (tight : label q u + ((edges q).get i).weight = label q v)
    (large : 4*(rad q p u+rad q p v) ≤ ((edges q).get i).weight)
    (caps : ((cache q p).get u).hard = false → NativeSoftBudgets.EnvelopeCaps (geometry q p) u)
    (nonneg : ((cache q p).get v).hard = false → 0 ≤ ((cache q p).get v).envelope.a.eval) :
    Pays q p ε u ((edges q).get i).weight v := by
  apply Or.inl
  apply lt_of_lt_of_le _ (floor_lower q p v nonneg)
  let w : ℝ := ((edges q).get i).weight
  have tightReal : (label q u : ℝ) + w = (label q v : ℝ) := by dsimp only [w]; exact_mod_cast tight
  have positive : 0 < w := by
    have pos : 0 < ((edges q).get i).weight := by simpa only [edges,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
    exact_mod_cast pos
  have ru : 0 ≤ rad q p u := ((cache q p).get u).radius.coe_nonneg
  have rv : 0 ≤ rad q p v := ((cache q p).get v).radius.coe_nonneg
  have scaled := mul_le_mul_of_nonneg_right small (add_nonneg (add_nonneg ru positive.le) rv)
  have actual : width q p ε u ((edges q).get i).weight v = ε*(rad q p u+w+rad q p v)/5 := by
    simp only [width,rad,w,NNReal.coe_add]
  rw [actual]
  change 4*(rad q p u + rad q p v) ≤ w at large
  linarith only [limit_upper q p u caps,tightReal,large,ru,rv,positive,scaled]

/-- With genuine paper budgets, every longer canonical edge is paid
automatically. The geometric solver accepts all inputs whose remaining
canonical edges pass the contracted-order or support test, with no
assumption on how their shortest paths split into hard or soft regions. -/
theorem paper_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (ε : ℝ) (ep : 0 < ε) (small : ε ≤ 1) (compare : DecidableLE ℝ) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    let p := NativeRadialCompiler.parameters q.addresses.size
    (∀ v (away : v ≠ q.source), let e := NativeCopiedBoundary.parent q v away
      ((edges q).get e.id).weight < 4*(rad q p e.tail+rad q p v) → Pays q p ε e.tail ((edges q).get e.id).weight v) →
    OutputChecker.check (NativeBaseJobs.solve es s p ε ep compare) s = true := by
  intro q p short
  have guard : 1 ≤ p.guard := by norm_num [p,NativeRadialCompiler.parameters]
  apply solve_checked es s p ε ep compare guard (fun v soft => (paper_bounds q v soft).1)
  intro v away
  let e := NativeCopiedBoundary.parent q v away
  by_cases smallEdge : (((edges q).get e.id).weight : ℝ) < 4*(rad q p e.tail+rad q p v)
  · exact short v away smallEdge
  · exact long q p ε small e.id e.tight (le_of_not_gt smallEdge) (fun soft => (paper_bounds q e.tail soft).1)
      (fun soft => (paper_bounds q v soft).2)

end UndirectedSSSP.NativeBaseReentries
