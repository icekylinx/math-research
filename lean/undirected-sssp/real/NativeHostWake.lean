import NativeSelectedPaths

/-! A soft late role receives its independent scalar clock from its actual
compiled hard host. An earlier-root host offer is present in the later
root's entry book and bounds the actual decorated callback's key. -/

noncomputable section

namespace UndirectedSSSP.NativeHostWake

open scoped NNReal
open NativeCuts (Clock Cut)
open NativeRoles (Address)
open NativeSelectedPaths (Context Seen CoversSite hard initial graph)
open NativeRootForest (Job Executed)
open NativePhysicalCalendar (Addressing State)
open NativeSchedule (Plan)
open MarkTree (Site)
open PhysicalBusiness (Body GraphRows)
open ClosedPhysicalRoot (Book Ports)
open ProxyCalendar (Fire Offer)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- An archived offer stamped by an earlier root was already present
when this opened root took its computed entry quotes. -/
theorem received_at_open (rows : GraphRows g point) (seeds : List Nat) (jobs : List (Job A T))
    (ordered : jobs.Pairwise (fun a b => a.id < b.id)) (book : Book A T) (o : Offer)
    (retained : o ∈ (NativeRootForest.run rows seeds jobs book).book.offers)
    (record : Executed A T) (opened : record ∈ (NativeRootForest.run rows seeds jobs book).opened)
    (earlier : o.sourceRoot < record.job.id) : o ∈ record.before.offers := by
  induction jobs generalizing book with
  | nil => simp [NativeRootForest.run] at opened
  | cons job rest ih =>
    unfold NativeRootForest.run at retained opened
    split at retained
    next on =>
      simp only [ite_eq_left on] at opened
      rcases List.mem_cons.mp opened with rfl | tail
      · rcases NativeRootForest.offer_origin rows seeds rest (job.run rows book).after o retained with after | later
        · exact ((job.origin rows book).2 o after).resolve_right (Nat.ne_of_lt earlier)
        · obtain ⟨r,seen,source⟩ := later
          have belongs := (NativeRootForest.entered rows seeds rest (job.run rows book).after r seen).1
          have wrong := (List.pairwise_cons.mp ordered).1 r.job belongs
          exact False.elim (Nat.lt_asymm (source ▸ earlier) wrong)
      · exact ih ordered.tail (job.run rows book).after retained tail
    next off =>
      simp only [ite_eq_right off] at opened
      exact ih ordered.tail book retained opened

private theorem current_upper (address : Nat) (force : ℝ) (offers : List Offer) (o : Offer)
    (present : o ∈ offers) (target : o.destination = address) :
    ScalarExecution.current address force offers ≤ o.scalar := by
  induction offers with
  | nil => contradiction
  | cons first rest ih =>
    rw [ScalarExecution.current]
    rcases List.mem_cons.mp present with rfl | later
    · rw [ite_eq_left target]
      exact min_le_left _ _
    · split
      · exact (min_le_right _ _).trans (ih later)
      · exact ih later

omit [DecidableEq A] [DecidableEq T] in
private theorem quote_upper (job : Job A T) (book : Book A T) (a : A) (o : Offer)
    (present : o ∈ book.offers) (root : o.targetRoot = job.id)
    (target : o.destination = (job.location.ports.template a).address) :
    job.quote book a ≤ o.scalar := by
  exact current_upper _ _ _ o (List.mem_filter.mpr ⟨present,beq_iff_eq.mpr root⟩) target

private theorem update_le {B : Type*} (updates : List (WindowExhaustion.Offer A))
    (machine : WindowExhaustion.Machine A B) (a : A) :
    (updates.foldl WindowExhaustion.update machine).key a ≤ machine.key a := by
  induction updates generalizing machine with
  | nil => exact le_rfl
  | cons first rest ih =>
    apply (ih (WindowExhaustion.update machine first)).trans
    change (if a = first.destination then _ else machine.key a) ≤ _
    split
    · exact min_le_left _ _
    · exact le_rfl

private def Downward {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (first : State A T tree) (f : Fire) (next : State A T tree) : Prop :=
  (∃ a, f.address = (loc.ports.template a).address ∧ f.key = first.machine.key a) ∧
    ∀ a, next.machine.key a ≤ first.machine.key a

private theorem licensed {tree sub : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T tree) sub lo hi) (embed : Site sub → Site tree)
    (lift : (Site sub → Cut ℝ) → Site tree → Cut ℝ) :
    ScalarExecution.Licensed (Downward loc) (NativePhysicalCalendar.decorate loc rows plan embed lift) := by
  induction plan with
  | skip => trivial
  | choose _ _ ih => exact fun state => ih state embed lift
  | @leaf mark lo hi bounds old =>
    cases found : loc.handle (embed (.vertex mark)) with
    | none => simp only [NativePhysicalCalendar.decorate,found,ScalarExecution.Licensed]
    | some a =>
      simp only [NativePhysicalCalendar.decorate,found,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro state f pending serial
      simp only [NativePhysicalCalendar.leafAction] at pending
      split at pending
      · contradiction
      · injection pending with equal
        subst f
        refine ⟨⟨a,rfl,rfl⟩,fun q => ?_⟩
        exact update_le _ _ q
  | cell _ _ _ il ir => exact ⟨il _ _,ir _ _⟩
  | within _ _ _ ih => exact ih embed lift
  | next _ _ _ il ir => exact ⟨il embed lift,ir embed lift⟩

omit [DecidableEq A] [DecidableEq T] in
private theorem chain_bound {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree}
    {first last : State A T tree} {n : Nat} {fires : List Fire}
    (chain : ScalarExecution.Chain (Downward loc) n first fires last) {f : Fire} (seen : f ∈ fires) :
    ∃ a, f.address = (loc.ports.template a).address ∧ f.key ≤ first.machine.key a := by
  induction chain with
  | nil => contradiction
  | cons _ event _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · obtain ⟨a,address,key⟩ := event.1
      exact ⟨a,address,key.le⟩
    · obtain ⟨a,address,bound⟩ := ih later
      exact ⟨a,address,bound.trans (event.2 a)⟩

/-- All actual callback keys at a registered real address are bounded
by its quote from the root's own entry book. Native updates only lower
the presently allocated machine key. -/
theorem callback_upper (rows : GraphRows g point) (job : Job A T) (book : Book A T) {f : Fire}
    (seen : f ∈ (job.run rows book).fires) (a : A) (address : f.address = (job.location.ports.template a).address)
    (injective : Function.Injective (fun q => (job.location.ports.template q).address)) :
    f.key ≤ job.quote book a := by
  let template := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let plan := NativePhysicalCalendar.decorate job.location rows template id id
  have chain := ScalarExecution.executed (Downward job.location) plan
    (licensed job.location rows template id id) book.next (job.initial book)
  obtain ⟨q,atQ,bound⟩ := chain_bound chain seen
  exact injective (atQ.symm.trans address) ▸ bound

section Roles

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es p}

abbrev late (x : Fin n) : Address n := ⟨x,.late⟩

/-- The hard station's exact snapshot donates the scalar wake supplied
by its compiled host record. The late terminal reads its own independent
raw clone, which is not used to evaluate this wake. -/
theorem archived (C : Context geometry) {x v : Fin n} (writer : Seen C (hard x)) (d : ℝ≥0)
    (source : writer.record.2.direct (hard x) = some d) (soft : geometry.stage.hard.get v = false)
    (host : ((NativeRoles.table geometry).get v).host = x) :
    let cache := NativeRoles.table geometry
    let target := NativeRoles.fire cache C.placed (late v)
    RegisteredReceivers.Archived C.run.book writer.record.1 target ((d : ℝ) + 16 * (cache.get v).envelope.beta) := by
  let cache := NativeRoles.table geometry
  let wake : NativeRoles.Wake n := ⟨x,v,(cache.get v).envelope.beta⟩
  let target := NativeRoles.fire cache C.placed (late v)
  let batch := NativeRoles.Wake.batch (edges := HardeningPipeline.edges es) cache C.placed wake
  have hasWake : wake ∈ NativeRoles.wakes cache := by
    simpa only [host] using NativeRoles.wake_registered geometry v soft
  have installed : batch ∈ C.rows.batches := by
    change batch ∈ _ ++ (NativeRoles.wakes cache).map _
    exact List.mem_append_right _ (List.mem_map.mpr ⟨wake,hasWake,rfl⟩)
  have fixed := ExteriorWrites.direct_source batch writer.record.1 writer.record.2 d
    (congrArg PhysicalBusiness.Donor.direct writer.address.symm) source
  have keeps : RegisteredReceivers.Honors C.rows C.run.book :=
    NativeRootReceipts.preserves C.rows (RegisteredReceivers.Honors C.rows) C.seeds C.jobs
      (fun j _ => RegisteredReceivers.commit j.location.ports C.rows) (initial (s := s)) (fun _ absent => by contradiction)
  exact keeps writer.record writer.logged.sample batch installed d fixed (.hostWake target wake.beta)
    (List.mem_singleton_self _) _ _ rfl

/-- A low role in a later root fires at a key no greater than the exact
hard host wake. The finite scalar and activation come from the real
compiled host callback rather than the destination's raw bank. -/
theorem low_clock (C : Context geometry) {x v : Fin n} (writer : Seen C (hard x)) (d : ℝ≥0)
    (source : writer.record.2.direct (hard x) = some d) (soft : geometry.stage.hard.get v = false)
    (host : ((NativeRoles.table geometry).get v).host = x)
    (forward : C.placed.root (hard x) < C.placed.root (late v)) (cover : CoversSite C (late v)) :
    ∃ receiver : Seen C (late v),
      receiver.record.1.key ≤ (d : ℝ) + 16 * ((NativeRoles.table geometry).get v).envelope.beta := by
  let price := (d : ℝ) + 16 * ((NativeRoles.table geometry).get v).envelope.beta
  let target := NativeRoles.fire (NativeRoles.table geometry) C.placed (late v)
  obtain ⟨cut,offered⟩ := archived C writer d source soft host
  let offer := ProxyCalendar.emit writer.record.1 target price (fun _ => cut)
  have earlier : offer.sourceRoot < offer.targetRoot := by
    change writer.record.1.root < C.placed.root (late v)
    rwa [writer.root]
  have enabled : GraphForest.rootEnabled C.seeds C.run.book (C.placed.root (late v)) = true :=
    (GraphActivation.enabled_iff _ _ _).mpr (.inr ⟨offer,offered,rfl,earlier⟩)
  obtain ⟨receiver⟩ := NativeSelectedPaths.seen_of_enabled C (late v) cover enabled
  refine ⟨receiver,?_⟩
  have origin := NativeRootForest.entered C.rows C.seeds C.jobs (initial (s := s)) receiver.rootRun receiver.opened
  have before := received_at_open C.rows C.seeds C.jobs C.ordered (initial (s := s)) offer offered
    receiver.rootRun receiver.opened (receiver.home.symm ▸ earlier)
  have firing : receiver.record.1 ∈ (receiver.rootRun.job.run C.rows receiver.rootRun.before).fires := by
    rw [← congrArg Executed.fires origin.2.1]
    exact receiver.firing
  obtain ⟨bottom,ports⟩ := C.ports receiver.rootRun.job origin.1
  have physical (a : Address n) : (receiver.rootRun.job.location.ports.template a).address = a.index.val := by
    rw [ports]
    rfl
  have key := callback_upper C.rows receiver.rootRun.job receiver.rootRun.before firing (late v)
    (receiver.address.trans (physical (late v)).symm) (fun a b addresses =>
      Address.index_injective (Fin.ext ((physical a).symm.trans (addresses.trans (physical b)))))
  have priceBound := quote_upper receiver.rootRun.job receiver.rootRun.before (late v) offer before
    receiver.home.symm (physical (late v)).symm
  have unmodified : offer.scalar = price := by
    have other : writer.record.1.root ≠ target.root := Nat.ne_of_lt earlier
    simp [offer,ProxyCalendar.emit,other]
  change receiver.record.1.key ≤ price
  rw [← unmodified]
  exact key.trans priceBound

end Roles

end UndirectedSSSP.NativeHostWake
