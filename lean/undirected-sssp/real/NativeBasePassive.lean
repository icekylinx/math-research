import NativeBaseSoftClocks

/-! Passive first-writer induction on selected, tight copied rows of the
ordinary execution. The static fee of each selected numbered row pays
the predecessor test in every recorded native cut. -/
noncomputable section
namespace UndirectedSSSP.NativeBasePassive

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedRows (Copy Registered)
open NativeBaseTiming (layout)
open NativeCopiedBoundary (cache edges label)
open NativeCopiedReceipts (compiled)
open NativeCopiedAdmission (Seen native jobs)
open NativeBaseJobs (placed rootCopy)
open NativeOldRegistration (base Demand)
open NativeRootForest (Job Executed)
open NativePhysicalCalendar (Sample)
open NativePassiveReceipts (Program admits)
open NativeRoles (Address Operation)
open ProxyCalendar.ObservedForest (barrier)
open RawRetirement (Protected)
open NativeBaseHardPaths (hard Path)
open NativeBaseSoftClocks (late host)
open OriginalOutput (Incident)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters} {ε : ℝ} {ep : 0 < ε}

abbrev slot (a : Address n) : Copy n 1 := ⟨a,0⟩
abbrev entry (v : Fin n) : Copy n 1 := ⟨⟨v,.entry⟩,0⟩
abbrev lateClone (v : Fin n) : Copy n 1 := ⟨⟨v,.lateClone⟩,0⟩

abbrev key (q : mask.Quotient) (params : Parameters) (a : Copy q.addresses.size 1) :=
  NativeCopiedRows.adjust (cache q params) (fun x => (((cache q params).get x.site).radius : ℝ)) a (label q a.site)

abbrev fee (q : mask.Quotient) (params : Parameters) (ε : ℝ) (x : Copy q.addresses.size 1)
    (w : ℝ≥0) (y : Copy q.addresses.size 1) : ℝ :=
  ε*(((cache q params).get x.site).radius + w + ((cache q params).get y.site).radius : ℝ≥0)/5

theorem job_home {job : Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (mem : job ∈ jobs (layout q params ε ep)) : job.id = (placed q params ε).root (rootCopy q) := by
  obtain ⟨a,live,home⟩ := NativeBaseJobs.occupied_role q params ε _ mem
  exact home.trans (NativeBasePropagation.same_root q params ε a live)

theorem unique {r t : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (first : r ∈ (native (layout q params ε ep)).opened) (second : t ∈ (native (layout q params ε ep)).opened) : r = t := by
  let L := layout q params ε ep
  have job (u : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1))
      (here : u ∈ (native L).opened) : u.job ∈ jobs L :=
    (NativeRootForest.entered (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) u here).1
  exact NativeJobChronology.opened_unique (compiled L) L.seeds (jobs L) (NativeBaseJobs.ordered q params ε _)
    (GraphForest.initial L.source) first second ((job_home (job r first)).trans (job_home (job t second)).symm)

/-- Check the contracted DFS order with exactly the available key gain.
A support bound also certifies this test without inspecting the tree. -/
def OrderedPayment (q : mask.Quotient) (params : Parameters) (ε : ℝ) (x y : Copy q.addresses.size 1) : Prop :=
  key q params x ≤ key q params y ∧
    NativeOldRegistration.test (key q params y - key q params x)
      ((NativeBaseJobs.F q params ε).location (base x.role) 0)
      ((NativeBaseJobs.F q params ε).location (base y.role) 0) = true

def Fits (q : mask.Quotient) (params : Parameters) (ε : ℝ) (x : Copy q.addresses.size 1) (w : ℝ≥0)
    (y : Copy q.addresses.size 1) : Prop :=
  key q params x + fee q params ε x w y ≤ key q params y ∨ OrderedPayment q params ε x y

def Leg (q : mask.Quotient) (params : Parameters) (ε : ℝ) (x : Copy q.addresses.size 1) (w : ℝ≥0)
    (y : Copy q.addresses.size 1) : Prop :=
  ∃ op ∈ NativeRoles.operations (edges q) (cache q params) params.guard,
    op.passive = true ∧ slot op.tail = x ∧ slot op.head = y ∧ ((edges q).get op.id).weight = w ∧
    label q x.site + w = label q y.site ∧
    (placed q params ε).root x = (placed q params ε).root (rootCopy q) ∧
    Fits q params ε x w y

private theorem leg_data {x y : Copy q.addresses.size 1} {w : ℝ≥0} (step : Leg q params ε x w y) :
    y.role ∈ NativeRoles.tickets (cache q params) ∧ label q x.site + w = label q y.site := by
  obtain ⟨op,gen,_,rfl,rfl,rfl,equal,_,_⟩ := step
  exact ⟨(NativeRoles.operations_roles _ _ gen).2.1,equal⟩

private theorem roster {a : Copy q.addresses.size 1} (declared : a.role ∈ NativeRoles.tickets (cache q params)) :
    a ∈ (compiled (layout q params ε ep)).tickets := by
  change a ∈ (NativeCopiedRows.roster (cache q params) (placed q params ε))
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨a.role,declared,List.mem_map.mpr ⟨a.slot,List.mem_finRange _,rfl⟩⟩,?_⟩
  obtain ⟨a,j⟩ := a
  obtain rfl : j = 0 := Subsingleton.elim ..
  rfl

private theorem leg_installed (guard : 1 ≤ params.guard) {x y : Copy q.addresses.size 1} {w : ℝ≥0}
    (step : Leg q params ε x w y) : (y,w) ∈ (compiled (layout q params ε ep)).internal x := by
  obtain ⟨op,gen,pass,rfl,rfl,rfl,_,_,_⟩ := step
  obtain ⟨k,known⟩ := NativeBaseHardPaths.numbered gen
  apply (NativeCopiedRows.raw_exact _ _ _ _).mpr
  exact ⟨⟨k,op,0,0,0⟩,NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard
    (fun a => a.role.index.val) (.original k op) known,pass,rfl,rfl,rfl⟩

def program (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε) (guard : 1 ≤ params.guard)
    (start : Fin q.addresses.size) (soft : ((cache q params).get start).hard = false) :
    Program (compiled (layout q params ε ep)) q.source where
  seed a := a = entry start
  leg := Leg q params ε
  truth a := label q a.site
  metric a := NativeCopiedBoundary.metric q a.site
  covered := by
    intro a path
    cases path with
    | entry seed =>
      subst a
      apply roster
      exact (NativeRoles.ticket_iff _ start .entry).mpr (by simp [NativeRoles.available,soft])
    | step _ edge => exact roster (leg_data edge).1
  installed := leg_installed guard
  tight := fun edge => (leg_data edge).2

theorem leg_paid {x y : Copy q.addresses.size 1} {w : ℝ≥0} (step : Leg q params ε x w y)
    {job : Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)} (mem : job ∈ jobs (layout q params ε ep)) :
    job.location.ports.ticketRoot x = job.location.ports.ticketRoot y ∧
    job.location.ports.adjust x (label q x.site) + barrier (job.location.address (job.location.ports.ticket x))
      (job.location.address (job.location.ports.ticket y)) ≤ job.location.ports.adjust y (label q y.site) := by
  obtain ⟨op,gen,_,rfl,rfl,rfl,_,home,payment⟩ := step
  obtain ⟨k,row⟩ := NativeBaseHardPaths.numbered gen
  have order := NativeBasePropagation.operation_root q params ε op gen
  have first := home.trans (job_home mem).symm
  have second := order.symm.trans first
  rw [NativeBaseJobs.job_ports _ _ _ _ mem]
  refine ⟨order,?_⟩
  change key q params (slot op.tail) + barrier (job.location.address (slot op.tail))
    (job.location.address (slot op.head)) ≤ key q params (slot op.head)
  rcases payment with short | ⟨gains,fits⟩
  · have previous := NativeBaseTiming.pointer_barrier mem (.original k op) row (slot op.tail) (slot op.head)
      rfl rfl first second
    rw [NativeBaseHardPaths.support_height] at previous
    exact (add_le_add le_rfl previous).trans short
  · have test := NativeBaseJobs.clock_test q params ε _ mem (slot op.tail) (slot op.head) first second (key q params (slot op.head) - key q params (slot op.tail))
    have cost := (NativeOldRegistration.localTest_barrier (sub_nonneg.mpr gains) _ _).mp (test.trans fits)
    linarith only [cost]

/-- A particular source write pays the native adjusted entry before
any callback can admit its true price. Its geometric margin refers
to the static full-support edge and the writer's recorded observation. -/
structure Release (q : mask.Quotient) (params : Parameters) (ε : ℝ) (ep : 0 < ε) (start : Fin q.addresses.size) where
  sender : Copy q.addresses.size 1
  seen : Seen (layout q params ε ep) sender
  written : DirectReceipts.Written (compiled (layout q params ε ep)) seen.record (entry start) .receipt (label q start)
  home : (placed q params ε).root (entry start) = seen.root.job.id
  separate : base sender.role ≠ base (entry start).role
  margin : seen.record.1.key + barrier (seen.root.job.location.address sender)
    (seen.root.job.location.address (entry start)) ≤ key q params (entry start)

theorem positioned {r : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1)}
    (opened : r ∈ (native (layout q params ε ep)).opened)
    (o : Sample (Copy q.addresses.size 1) (Copy q.addresses.size 1) r.job.tree) (used : o ∈ r.samples) :
    NativeSchedule.Positioned (r.job.opening r.before) (r.job.cap r.before) o.reading := by
  let L := layout q params ε ep
  apply NativePassiveReceipts.job_sample_positioned r.job (compiled L) r.before
  change o ∈ r.result.1.samples at used
  rwa [NativeEntryRelease.executed_result (compiled L) L.seeds (jobs L) (GraphForest.initial L.source) r opened] at used

theorem closed (guard : 1 ≤ params.guard) {start : Fin q.addresses.size} (soft : ((cache q params).get start).hard = false)
    (release : Release q params ε ep start) :
    let L := layout q params ε ep
    let p := program q params ε ep guard start soft
    ∀ r ∈ (native L).opened, ∀ o ∈ r.samples, p.Complete r.job.location o := by
  intro L p
  have verified (r : Executed (Copy q.addresses.size 1) (Copy q.addresses.size 1))
      (opened : r ∈ (native L).opened) (o : Sample _ _ r.job.tree) (observed : o ∈ r.samples) :
      p.Paid r.job.location o := by
    obtain rfl := unique (ep := ep) opened release.seen.opened
    have mem := NativeBaseTiming.root_member release.seen
    have ports := NativeBaseJobs.job_ports q params ε _ mem
    have addr := NativeBaseJobs.address_inverse q params ε _ mem _ release.sender
      (NativeBaseTiming.assigned release.seen release.seen.root rfl)
    change release.seen.root.job.location.address release.sender = release.seen.sample.reading.address at addr
    apply p.paid_of_position _ _ (NativeBaseTiming.tree_nonnegative release.seen) (positioned opened o observed)
    · intro x seed due _
      change x = entry start at seed
      subst x
      apply NativeEntryRelease.same_root (compiled L) L.seeds (jobs L) L.source release.seen.root opened release.seen.sample o
        release.seen.archived observed (entry start) (label q start) release.written
      · rw [ports]
        exact release.home
      · rw [ports,← addr]
        exact fun h => release.separate ((NativeBaseJobs.address_eq_base q params ε _ mem _ _
          release.seen.home.symm release.home).mp h)
      · rw [ports,← addr]
        exact release.margin
      · exact due
    · intro x y w step
      exact .inr (leg_paid step mem)
  have adjust (job : Job (Copy q.addresses.size 1) (Copy q.addresses.size 1)) (member : job ∈ jobs L) :
      ∀ a, Monotone (job.location.ports.adjust a) := by
    rw [NativeBaseJobs.job_ports _ _ _ _ member]
    exact NativeCopiedRows.adjust_order _ _
  exact (NativePassiveReceipts.forest_exact p L.seeds (jobs L) (GraphForest.initial L.source)
    (NativePassiveReceipts.initial_good (A := Copy q.addresses.size 1) p L.source rfl) adjust verified).2

/-- The actual original hard edge releases I. The only local charge is
the support width paid from the edge length and the native entry key. -/
theorem release_from_hard (compare : DecidableLE ℝ) (small : ε ≤ 1) (guard : 1 ≤ params.guard)
    {u v : Fin q.addresses.size} (path : Path q params u) (soft : ((cache q params).get v).hard = false)
    (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph (edges q)) i u ((edges q).get i).weight v)
    (tight : label q u + ((edges q).get i).weight = label q v)
    (paid : (label q u : ℝ) + fee q params ε (hard u) ((edges q).get i).weight (entry v) ≤
      key q params (entry v)) : Nonempty (Release q params ε ep v) := by
  let data := cache q params
  let w := ((edges q).get i).weight
  let sender : NativeRoles.Source q.addresses.size := ⟨.hard,.direct ⟨u,.hard⟩⟩
  let op := NativeRoles.attach (edges q) i u v edge sender ⟨.entry,.write .receipt⟩
  have found := NativeRoles.exterior_soft_slots data params.guard i u v edge
    (NativeRoles.boundary_of_hard_left data path.mark) soft (NativeRoles.exterior_hard_source data params.guard path.mark)
  have gen : op ∈ NativeRoles.operations (edges q) data params.guard :=
    NativeRoles.directed_mem_operations data params.guard i edge found.1
  obtain ⟨k,known⟩ := NativeBaseHardPaths.numbered gen
  let command : Registered (edges q) 1 := ⟨k,op,0,0,0⟩
  obtain ⟨x⟩ := NativeBasePropagation.observed q params ε ep (hard u) (NativeBaseHardPaths.hard_real path.mark)
  obtain ⟨bank,clock⟩ := NativeBaseHardPaths.propagate (ep := ep) compare small guard path x
  have donor : NativeCopiedReceipts.Callback (placed q params ε) command x.record (label q u) :=
    .direct ⟨u,.hard⟩ rfl rfl x.address.symm bank
  have stored := donor.written (NativeBaseForest.installed (geometry q params) ε ep.le params.guard guard
    (fun a => a.role.index.val) (.original k op) known) (order := .receipt) rfl
  have home : (placed q params ε).root (entry v) = x.root.job.id :=
    (NativeBasePropagation.operation_root q params ε op gen).symm.trans x.home.symm
  refine ⟨⟨hard u,x,?_,home,?_,?_⟩⟩
  · change DirectReceipts.Written _ x.record (entry v) .receipt (label q u + w) at stored
    rwa [tight] at stored
  · intro equal
    cases congrArg Address.role equal
  · have previous := NativeBaseTiming.pointer_barrier (ep := ep) (job := x.root.job) (NativeBaseTiming.root_member (ep := ep) x) (.original k op) known
      (hard u) (entry v) rfl rfl x.home.symm home
    rw [NativeBaseHardPaths.support_height] at previous
    rw [clock]
    exact (add_le_add le_rfl previous).trans paid

/-- A genuine numbered tight body step (entry or J donor to J or either
terminal clone) obtains its registered copied raw row from the common
old-base compiler. The inequality involves only static input values. -/
theorem of_body {j : Fin (geometry q params).bodyCount} {x y : Address q.addresses.size} {w : ℝ≥0}
    (leg : NativeBodyPaths.Leg (geometry q params) j x w y)
    (home : (placed q params ε).root (slot x) = (placed q params ε).root (rootCopy q))
    (charge : Fits q params ε (slot x) w (slot y)) :
    Leg q params ε (slot x) w (slot y) := by
  let placement : NativeRoles.Placement q.addresses.size := ⟨fun _ => 0,fun _ => 0⟩
  have actual := leg.registered params.guard placement (fun _ => none)
  obtain ⟨op,stored,pass,tail,head,cost⟩ := (NativeRoles.raw_membership _ x y w).mp actual
  refine ⟨op,stored,pass,congrArg slot tail,congrArg slot head,cost,?_,home,charge⟩
  obtain ⟨d,previous,next⟩ := leg.2.2.2.2.2
  have e1 : label q x.site = d := le_antisymm ((NativeCopiedBoundary.metric q x.site).2 _ previous.1)
    (previous.2 _ (NativeCopiedBoundary.metric q x.site).1)
  have e2 : label q y.site = d+w := le_antisymm ((NativeCopiedBoundary.metric q y.site).2 _ next.1)
    (next.2 _ (NativeCopiedBoundary.metric q y.site).1)
  exact (congrArg (· + w) e1).trans e2.symm

theorem static_key (q : mask.Quotient) (params : Parameters) (a : Copy q.addresses.size 1) (soft : a.role.role ≠ .hard) :
    key q params a = (label q a.site : ℝ) - ((cache q params).get a.site).radius +
      ((cache q params).get a.site).envelope.a.eval/4 := by
  obtain ⟨⟨v,r⟩,k⟩ := a
  cases r <;> first | contradiction | unfold key NativeCopiedRows.adjust NativeRoles.adjusted; simp [Copy.site,PhysicalPrices.passive,PhysicalPrices.debt]

private theorem diagonal {t : MarkTree.Tree ℝ} (a : MarkTree.Site t) : barrier a a = 0 := by
  induction a with
  | vertex => rfl
  | left _ ih => exact ih
  | right _ ih => exact ih

/-- The H terminal and its own passive clone share their allocated
base leaf. The true host arm and its compiled envelope therefore suffice
for admission at the recorded real H, regardless of the order of the
interior physical retirements. -/
theorem late_admitted {v : Fin q.addresses.size} (y : Seen (layout q params ε ep) (late v))
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) v) :
    admits y.root.job.location y.sample (lateClone v) (label q v) := by
  have mem := NativeBaseTiming.root_member y
  have ports := NativeBaseJobs.job_ports q params ε _ mem
  have place := NativeBaseJobs.address_inverse q params ε _ mem _ (late v) (NativeBaseTiming.assigned y y.root rfl)
  change y.root.job.location.address (late v) = y.sample.reading.address at place
  have same := (NativeBaseJobs.address_eq_base q params ε _ mem (lateClone v) (late v)
    y.home.symm y.home.symm).mpr rfl
  apply NativePhysicalCalendar.gate_deadline y.root.job.location (positioned y.opened y.sample y.archived)
  apply Or.inr
  rw [ports]
  refine ⟨y.home.symm,?_⟩
  change key q params (lateClone v) + barrier (y.root.job.location.address (lateClone v))
    y.sample.reading.address ≤ y.record.1.key
  rw [same,place,diagonal,add_zero,static_key q params (lateClone v) (by intro eq; cases eq)]
  have arm := (NativeRoles.host_sound (geometry q params) v).2
  have via := (NativeCopiedBoundary.metric q v).2 _
    ((NativeCopiedBoundary.metric q (host q params v)).1.append arm)
  have dist : (label q v : ℝ) ≤ (label q (host q params v) : ℝ) + ((cache q params).get v).radius := by
    exact_mod_cast via
  have first := caps.passive
  have beta := NativeDelays.cached_beta_nonneg (geometry q params) v
  have bound := NativeBaseSoftClocks.late_lower y
  change (label q v : ℝ) - ((cache q params).get v).radius + ((cache q params).get v).envelope.a.eval/4 ≤ _
  linarith

/-- Every paid positive interior prefix has its exact terminal bank
at H. The seed, internal receipts and terminal clone always use their
separately numbered physical cells. -/
theorem late_bank (guard : 1 ≤ params.guard) {start v : Fin q.addresses.size}
    (soft : ((cache q params).get start).hard = false) (release : Release q params ε ep start)
    (path : Protected (· = entry start) (Leg q params ε) (lateClone v))
    (caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) v)
    (y : Seen (layout q params ε ep) (late v)) :
    y.record.2.bank.done (lateClone v) = some (label q v) :=
  (closed guard soft release y.root y.opened y.sample y.archived).2 _ path (late_admitted y caps)

theorem step_home {x y : Copy q.addresses.size 1} {w : ℝ≥0} (step : Leg q params ε x w y) :
    (placed q params ε).root y = (placed q params ε).root (rootCopy q) := by
  obtain ⟨op,gen,_,rfl,rfl,_,_,home,_⟩ := step
  exact (NativeBasePropagation.operation_root q params ε op gen).symm.trans home

theorem path_home {start : Fin q.addresses.size} {x : Copy q.addresses.size 1}
    (release : Release q params ε ep start) (path : Protected (· = entry start) (Leg q params ε) x) :
    (placed q params ε).root x = (placed q params ε).root (rootCopy q) := by
  cases path with
  | entry seed => exact seed ▸ release.home.trans (job_home (ep := ep) (NativeBaseTiming.root_member release.seen))
  | step _ step => exact step_home step

/-- Translate the original numbered shortest suffix inside a real body
to its selected receipt or terminal clone, keeping its exterior entry. -/
theorem lift (j : Fin (geometry q params).bodyCount) {start : Fin q.addresses.size}
    (release : Release q params ε ep start) {a : Address q.addresses.size}
    (path : Protected (NativeBodyPaths.Seed start) (NativeBodyPaths.Leg (geometry q params) j) a)
    (fees : ∀ {x w y}, NativeBodyPaths.Leg (geometry q params) j x w y → Fits q params ε (slot x) w (slot y)) :
    Protected (· = entry start) (Leg q params ε) (slot a) := by
  induction path with
  | entry seed => exact .entry (congrArg slot seed)
  | step _ leg ih => exact .step ih (of_body leg (path_home release ih) (fees leg))

/-- Conditions on the input and the paid path alone. The first
physical writer has a hard source prefix, then the passive path can
visit any number of soft interior vertices before the desired H. -/
structure Arrival (q : mask.Quotient) (params : Parameters) (ε : ℝ) (v : Fin q.addresses.size) where
  tail : Fin q.addresses.size
  start : Fin q.addresses.size
  prefixPath : Path q params tail
  soft : ((cache q params).get start).hard = false
  softAtEnd : ((cache q params).get v).hard = false
  id : Fin q.packed.size
  edge : Incident (OriginalRows.graph (edges q)) id tail ((edges q).get id).weight start
  tight : label q tail + ((edges q).get id).weight = label q start
  entryPaid : (label q tail : ℝ) + fee q params ε (hard tail) ((edges q).get id).weight (entry start) ≤ key q params (entry start)
  bodyPath : Protected (· = entry start) (Leg q params ε) (lateClone v)
  caps : NativeSoftBudgets.EnvelopeCaps (geometry q params) v

open NativeCopiedBoundary (Boundary Choice)
open NativeBasePropagation (price firing)

def chooseTerminal (e : Boundary q params) (soft : ((cache q params).get e.pred.tail).hard = false) : Choice e :=
  ⟨⟨.lateClone,.terminal ⟨e.pred.tail,.late⟩⟩,NativeRoles.exterior_late_terminal_source _ _ soft⟩

theorem price_of_arrival (compare : DecidableLE ℝ) (small : ε ≤ 1) (guard : 1 ≤ params.guard)
    (e : Boundary q params) (reach : Arrival q params ε e.pred.tail) :
    price ε ep e (chooseTerminal e reach.softAtEnd) = some (label q e.pred.tail) := by
  obtain ⟨release⟩ := release_from_hard (ep := ep) compare small guard reach.prefixPath reach.soft
    reach.id reach.edge reach.tight reach.entryPaid
  exact late_bank (ep := ep) guard reach.soft release reach.bodyPath reach.caps (firing ε ep e (chooseTerminal e reach.softAtEnd))

/-- An original boundary row can be issued from a reached hard station,
the direct H at a first soft site, or the actual H carrying a retired
terminal clone at the end of a positive soft-body suffix. -/
theorem solve_checked (es : InputEdges n m ℝ≥0) (s : Fin n) (params : Parameters) (ε : ℝ)
    (ep : 0 < ε) (small : ε ≤ 1) (guard : 1 ≤ params.guard) (compare : DecidableLE ℝ) :
    let q := (ExecutableFrontend.sourceMask es s).quotient
    (∀ e : Boundary q params, Path q params e.pred.tail ∨ Nonempty (NativeBaseSoftClocks.Arrival q params ε e.pred.tail) ∨
      Nonempty (Arrival q params ε e.pred.tail)) →
      OutputChecker.check (NativeBaseJobs.solve es s params ε ep compare) s = true := by
  intro q upstream
  classical
  have offers (e : Boundary q params) : ∃ w : Choice e, price ε ep e w = some (label q e.pred.tail) := by
    rcases upstream e with path | direct | terminal
    · let w : Choice e := ⟨⟨.hard,.direct ⟨e.pred.tail,.hard⟩⟩,NativeRoles.exterior_hard_source _ _ path.mark⟩
      exact ⟨w,NativeBaseHardPaths.price_of_path compare small guard e w path⟩
    · exact ⟨_,NativeBaseSoftClocks.price_of_arrival compare small guard e (Classical.choice direct)⟩
    · exact ⟨_,price_of_arrival compare small guard e (Classical.choice terminal)⟩
  exact NativeBasePropagation.finish_checked compare q params ε ep guard (fun e => (offers e).choose)
    (fun e _ => (offers e).choose_spec)

end UndirectedSSSP.NativeBasePassive
