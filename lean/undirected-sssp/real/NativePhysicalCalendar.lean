import ExecutionBridge

/-! Lift the actual closed-root physical callback into the per-node native
interpreter. Each selected leaf applies the literal business action at its
native cut map, and its archived physical sample shares that reading. -/

noncomputable section

namespace UndirectedSSSP.NativePhysicalCalendar

open scoped NNReal
open NativeCuts (Clock Cut)
open NativeSchedule (Plan Layout Reading lowerCut)
open ProxyCalendar (Fire)
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (Body GraphRows)
open OriginalOutput (Graph)
open MarkTree (Site)
open WindowExhaustion (Machine Offer)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {graph : Graph V ℝ≥0 Id} {point : T → V}

/-- Real leaves dispatch registered handles; all port targets are looked up
through typed sites in this root's tree. Virtual sites can also be queried
by `Reading.cut` without acquiring a real callback. -/
structure Addressing (A T : Type*) (tree : MarkTree.Tree ℝ) where
  ports : Ports A T
  handle : Site tree → Option A
  address : A → Site tree

structure Sample (A T : Type*) (tree : MarkTree.Tree ℝ) where
  handle : A
  reading : Reading tree
  before : Body T
  snapshot : Body T

structure State (A T : Type*) (tree : MarkTree.Tree ℝ) where
  machine : Machine A (Book A T)
  samples : List (Sample A T tree)

abbrev State.book {tree : MarkTree.Tree ℝ} (s : State A T tree) : Book A T := s.machine.body

def initial {tree : MarkTree.Tree ℝ} (book : Book A T) (force : A → ℝ) (opening : ℝ) : State A T tree :=
  ⟨⟨book,force,fun _ => opening,fun _ => false⟩,[]⟩

def cutsFor {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (cuts : Site tree → Cut ℝ) : A → Cut ℝ :=
  fun a => cuts (loc.address a)

/-- The richer physical sample is taken from the just-committed book. The
one-time leaf update and local offer delivery use WindowExhaustion's
existing machine operations. -/
def act {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) (fire : Fire) (state : State A T tree) : State A T tree :=
  let result := ClosedPhysicalRoot.work loc.ports rows (cutsFor loc cuts) handle fire.key state.book
  let sample := result.1.samples.head (by simp [result, ClosedPhysicalRoot.work])
  let reading : Reading tree := ⟨sample.1,leaf,cuts⟩
  let next := {state.machine with body := result.1, finished := fun a => a == handle || state.machine.finished a}
  ⟨result.2.foldl WindowExhaustion.update next,⟨handle,reading,state.book.physical,sample.2⟩ :: state.samples⟩

def leafAction {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) : NativeSchedule.Action (State A T tree) where
  pending := fun s =>
    if s.machine.finished handle then none
    else some (ClosedPhysicalRoot.event loc.ports handle (s.machine.key handle) s.book.next)
  business := act loc rows leaf handle cuts

def liftReading {tree full : MarkTree.Tree ℝ} (embed : Site tree → Site full)
    (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ) (r : Reading tree) : Reading full :=
  ⟨r.event,embed r.address,lift r.cut⟩

/-- Preserve all native timing instructions and state-dependent window
choices. Replace each template leaf with the addressed closed-root
callback, using its actual inherited native cut map. -/
def decorate {full : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : GraphRows graph point) :
    {tree : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} → Plan (State A T full) tree lo hi →
      (Site tree → Site full) → ((Site tree → Cut ℝ) → Site full → Cut ℝ) → Plan (State A T full) tree lo hi
  | _, _, _, .skip bounds, _, _ => .skip bounds
  | _, _, _, .choose bounds current, embed, lift => .choose bounds fun s => decorate loc rows (current s) embed lift
  | _, _, hi, .leaf m bounds _, embed, lift =>
    let leaf := embed (.vertex m)
    match loc.handle leaf with
    | none => .skip bounds
    | some handle => .leaf m bounds (leafAction loc rows leaf handle (lift (fun _ => hi)))
  | _, _, _, .cell cell left right, embed, lift =>
    .cell cell
      (decorate loc rows left (embed ∘ Site.left) (fun cuts => lift (PhysicalBusiness.leftView cell cuts)))
      (decorate loc rows right (embed ∘ Site.right) (fun cuts => lift (PhysicalBusiness.rightView cell cuts)))
  | _, _, _, .within before inner after, embed, lift => .within before (decorate loc rows inner embed lift) after
  | _, _, _, .next first between later, embed, lift =>
    .next (decorate loc rows first embed lift) between (decorate loc rows later embed lift)

/-- Timing layouts use a template leaf to register a site, and use the
actual machine key and work at that site when decorated. -/
def leaf {full : MarkTree.Tree ℝ} (marked : Bool) : Layout (State A T full) (.vertex marked) :=
  .leaf marked ⟨fun _ => none, fun _ s => s⟩

def compile {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (layout : Layout (State A T tree) tree) (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) :=
  decorate loc rows (NativeSchedule.compile layout lo hi bounds) id id

def run {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (layout : Layout (State A T tree) tree) (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (state : State A T tree) : State A T tree × List (Reading tree) :=
  NativeSchedule.run (compile loc rows layout lo hi bounds) state.book.next state

private theorem liftLeft {l r full : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
    (embed : Site (.join l cell.width r) → Site full)
    (lift : (Site (.join l cell.width r) → Cut ℝ) → Site full → Cut ℝ) (reading : Reading l) :
    liftReading embed lift (NativeSchedule.fromLeft (r := r) cell reading) =
      liftReading (embed ∘ Site.left) (fun cuts => lift (PhysicalBusiness.leftView cell cuts)) reading := by
  rfl

private theorem liftRight {l r full : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
    (embed : Site (.join l cell.width r) → Site full)
    (lift : (Site (.join l cell.width r) → Cut ℝ) → Site full → Cut ℝ) (reading : Reading r) :
    liftReading embed lift (NativeSchedule.fromRight (l := l) cell reading) =
      liftReading (embed ∘ Site.right) (fun cuts => lift (PhysicalBusiness.rightView cell cuts)) reading := by
  rfl

/-- The independent native serial clock and the closed-root book agree.
The sample archive projects to precisely the native readings, with the same
site address and inherited cut function. -/
theorem decorate_run {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : GraphRows graph point)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T full) tree lo hi)
    (embed : Site tree → Site full) (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ)
    (serial : Nat) (state : State A T full) (starts : state.book.next = serial) :
    let out := NativeSchedule.run (decorate loc rows plan embed lift) serial state
    out.1.book.next = serial + out.2.length ∧
      out.1.samples.map Sample.reading = (out.2.map (liftReading embed lift)).reverse ++ state.samples.map Sample.reading := by
  classical
  induction plan generalizing serial state with
  | skip bounds => exact ⟨by simpa [NativeSchedule.run,decorate] using starts, rfl⟩
  | choose bounds current ih => exact ih state embed lift serial state starts
  | @leaf m lo hi bounds template =>
    let leaf := embed (.vertex m)
    let cuts := lift (fun _ => hi)
    cases chosen : loc.handle leaf with
    | none => simpa [decorate, NativeSchedule.run, leaf, chosen] using starts
    | some handle =>
      have installed : decorate loc rows (.leaf m bounds template) embed lift =
          .leaf m bounds (leafAction loc rows leaf handle cuts) := by
        have assigned : loc.handle (embed (.vertex m)) = some handle := chosen
        simp only [decorate, assigned]
        rfl
      rw [installed]
      by_cases done : state.machine.finished handle = true
      · simpa [NativeSchedule.run, leafAction, done] using starts
      · let f := ClosedPhysicalRoot.event loc.ports handle (state.machine.key handle) state.book.next
        have openLeaf : (leafAction loc rows leaf handle cuts).pending state = some f := by
          simp [leafAction, done, f]
        by_cases inside : NativeSchedule.Contains lo hi f.key
        · have logged : (act loc rows leaf handle cuts {f with serial := serial} state).book.next = state.book.next + 1 := by
            unfold act State.book
            rw [(ClosedPhysicalRoot.delivered _ _).1]
            rfl
          have event : ClosedPhysicalRoot.event loc.ports handle f.key state.book.next = {f with serial := serial} := by
            unfold f
            simp [ClosedPhysicalRoot.event,starts]
          have archive : (act loc rows leaf handle cuts {f with serial := serial} state).samples.map Sample.reading =
              ⟨{f with serial := serial},leaf,cuts⟩ :: state.samples.map Sample.reading := by
            change (⟨ClosedPhysicalRoot.event loc.ports handle f.key state.book.next,leaf,cuts⟩ : Reading full) :: _ = _
            rw [event]
          simp only [NativeSchedule.run, openLeaf, ite_eq_left inside, List.length_cons, List.length_nil, Nat.zero_add,
            List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
          exact ⟨logged.trans (congrArg (· + 1) starts), archive⟩
        · simp [NativeSchedule.run, openLeaf, inside, starts]
  | cell cell left right il ir =>
    let leftPlan := decorate loc rows left (embed ∘ Site.left) (fun c => lift (PhysicalBusiness.leftView cell c))
    let rightPlan := decorate loc rows right (embed ∘ Site.right) (fun c => lift (PhysicalBusiness.rightView cell c))
    let early := NativeSchedule.run leftPlan serial state
    let later := NativeSchedule.run rightPlan (serial+early.2.length) early.1
    have first := il (embed ∘ Site.left) (fun c => lift (PhysicalBusiness.leftView cell c)) serial state starts
    have last := ir (embed ∘ Site.right) (fun c => lift (PhysicalBusiness.rightView cell c))
      (serial + early.2.length) early.1 first.1
    change later.1.book.next = serial + (early.2.map (NativeSchedule.fromLeft cell) ++ later.2.map (NativeSchedule.fromRight cell)).length ∧
      later.1.samples.map Sample.reading =
        ((early.2.map (NativeSchedule.fromLeft cell) ++ later.2.map (NativeSchedule.fromRight cell)).map (liftReading embed lift)).reverse ++
          state.samples.map Sample.reading
    refine ⟨?_,?_⟩
    · simpa only [List.length_append,List.length_map,Nat.add_assoc] using last.1
    · rw [last.2,first.2]
      simp only [List.map_append,List.reverse_append,List.map_map,Function.comp_def,liftLeft,liftRight,List.append_assoc]
      rfl
  | within _ _ _ ih => exact ih embed lift serial state starts
  | next first sep rest il ir =>
    let early := NativeSchedule.run (decorate loc rows first embed lift) serial state
    let later := NativeSchedule.run (decorate loc rows rest embed lift) (serial+early.2.length) early.1
    have h₁ := il embed lift serial state starts
    have h₂ := ir embed lift (serial+early.2.length) early.1 h₁.1
    change later.1.book.next = serial + (early.2 ++ later.2).length ∧
      later.1.samples.map Sample.reading = ((early.2 ++ later.2).map (liftReading embed lift)).reverse ++ state.samples.map Sample.reading
    refine ⟨?_,?_⟩
    · simpa only [List.length_append,Nat.add_assoc] using h₂.1
    · rw [h₂.2,h₁.2]
      simp only [List.map_append,List.reverse_append,List.append_assoc]
      rfl


theorem act_book {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (site : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) (fire : Fire) (state : State A T tree) :
    (act loc rows site handle cuts fire state).book =
      (ClosedPhysicalRoot.work loc.ports rows (cutsFor loc cuts) handle fire.key state.book).1 := by
  unfold act State.book
  exact (ClosedPhysicalRoot.delivered _ _).1

/-- Each archived observation is an actual recorded template, with its
passive closure calculated using that observation's own native cut map. -/
structure Logged {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (o : Sample A T tree) (book : Book A T) : Prop where
  assigned : loc.handle o.reading.address = some o.handle
  event : (o.handle,o.reading.event) ∈ book.events
  sample : (o.reading.event,o.snapshot) ∈ book.samples
  template : o.reading.event = ClosedPhysicalRoot.event loc.ports o.handle o.reading.event.key o.reading.event.serial
  passive : o.snapshot = rows.passive (ClosedPhysicalRoot.gate loc.ports (cutsFor loc o.reading.cut)) o.reading.event o.before

def Valid {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (src : V) (state : State A T tree) : Prop :=
  PhysicalBusiness.Sound graph src point state.book.physical ∧ ∀ o ∈ state.samples, Logged loc rows o state.book

private theorem act_valid {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (site : Site tree) (handle : A) (assigned : loc.handle site = some handle) (cuts : Site tree → Cut ℝ)
    (fire : Fire) (state : State A T tree) (src : V) (before : Valid loc rows src state) :
    Valid loc rows src (act loc rows site handle cuts fire state) := by
  let used := cutsFor loc cuts
  let event := ClosedPhysicalRoot.event loc.ports handle fire.key state.book.next
  let snap := rows.passive (ClosedPhysicalRoot.gate loc.ports used) event state.book.physical
  let sample : Sample A T tree := ⟨handle,⟨event,site,cuts⟩,state.book.physical,snap⟩
  unfold Valid
  rw [act_book]
  refine ⟨rows.sound (ClosedPhysicalRoot.gate loc.ports used) (fun _ y => used (loc.ports.destination y))
    event state.book.physical before.1, ?_⟩
  intro o seen
  change o ∈ sample :: state.samples at seen
  rcases List.mem_cons.mp seen with rfl | past
  · exact ⟨assigned,List.mem_cons_self ..,List.mem_cons_self ..,rfl,rfl⟩
  · obtain ⟨placed,fired,logged,template,passive⟩ := before.2 o past
    exact ⟨placed,List.mem_cons_of_mem _ fired,List.mem_cons_of_mem _ logged,template,passive⟩

private theorem licensed {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : GraphRows graph point)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T full) tree lo hi) (embed : Site tree → Site full)
    (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ) (src : V) :
    ScalarExecution.Licensed (fun s _ t => Valid loc rows src s → Valid loc rows src t)
      (decorate loc rows plan embed lift) := by
  induction plan with
  | skip => trivial
  | choose bounds current ih => exact fun s => ih s embed lift
  | @leaf m lo hi bounds old =>
    let site := embed (.vertex m)
    cases h : loc.handle site with
    | none =>
      have assigned : loc.handle (embed (.vertex m)) = none := h
      simp only [decorate, assigned, ScalarExecution.Licensed]
    | some a =>
      have assigned : loc.handle (embed (.vertex m)) = some a := h
      simp only [decorate, assigned, ScalarExecution.Licensed, ScalarExecution.SoundAction]
      intro s f pending n hstate
      exact act_valid loc rows site a h _ _ s src hstate
  | cell _ _ _ il ir => exact ⟨il _ _, ir _ _⟩
  | within _ _ _ ih => exact ih embed lift
  | next _ _ _ il ir => exact ⟨il embed lift, ir embed lift⟩

omit [DecidableEq A] in
private theorem chain_valid {tree : MarkTree.Tree ℝ} {loc : Addressing A T tree} (rows : GraphRows graph point)
    {src : V} {n : Nat} {first last : State A T tree} {events : List Fire}
    (chain : ScalarExecution.Chain (fun s _ t => Valid loc rows src s → Valid loc rows src t) n first events last)
    (before : Valid loc rows src first) : Valid loc rows src last := by
  induction chain with
  | nil => exact before
  | cons serial step later ih => exact ih (step before)

omit [DecidableEq A] in
theorem initial_valid {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (book : Book A T) (force : A → ℝ) (opening : ℝ) (src : V)
    (sound : PhysicalBusiness.Sound graph src point book.physical) :
    Valid loc rows src (initial (tree := tree) book force opening) :=
  ⟨sound, fun _ h => by contradiction⟩

/-- A direct native executor may assemble the timing plan during its run.
Every decorated plan uses the same physical book and observation laws. -/
theorem interpreted {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    {lo : ℝ} {hi : Cut ℝ} (template : Plan (State A T tree) tree lo hi)
    (state : State A T tree) (src : V) (valid : Valid loc rows src state) :
    let out := NativeSchedule.run (decorate loc rows template id id) state.book.next state
    Valid loc rows src out.1 ∧
      NativeSchedule.Serial state.book.next (out.2.map Reading.event) ∧
      (∀ i, NativeCuts.Occurrences (lowerCut lo) hi (out.2.map fun r => r.cut i)) ∧
      (∀ r ∈ out.2, NativeSchedule.Positioned lo hi r) ∧
      out.1.book.next = state.book.next + out.2.length ∧
      out.1.samples.map Sample.reading = out.2.reverse ++ state.samples.map Sample.reading := by
  let plan := decorate loc rows template id id
  let history := ScalarExecution.executed (fun s _ t => Valid loc rows src s → Valid loc rows src t)
    plan (licensed loc rows template id id src) state.book.next state
  have agreement := decorate_run loc rows template id id state.book.next state rfl
  have same : (liftReading (id : Site tree → Site tree) id) = id := by
    funext r
    cases r
    rfl
  exact ⟨chain_valid rows history valid,NativeSchedule.serials plan ..,fun i => NativeSchedule.occurrences plan i ..,
    (fun r h => NativeSchedule.positioned plan state.book.next state r h),agreement.1,
    by simpa only [same,List.map_id_fun,id_eq] using agreement.2⟩

theorem run_spec {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (layout : Layout (State A T tree) tree) (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (state : State A T tree) (src : V) (valid : Valid loc rows src state) :
    let out := run loc rows layout lo hi bounds state
    Valid loc rows src out.1 ∧
      NativeSchedule.Serial state.book.next (out.2.map Reading.event) ∧
      (∀ i, NativeCuts.Occurrences (lowerCut lo) hi (out.2.map fun r => r.cut i)) ∧
      (∀ r ∈ out.2, NativeSchedule.Positioned lo hi r) ∧
      out.1.book.next = state.book.next + out.2.length ∧
      out.1.samples.map Sample.reading = out.2.reverse ++ state.samples.map Sample.reading := by
  exact interpreted loc rows (NativeSchedule.compile layout lo hi bounds) state src valid

/-- At every emitted reading the final book contains the actual physical
sample at that same event, calculated using the reading's own gate. -/
theorem observed {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows graph point)
    (layout : Layout (State A T tree) tree) (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (state : State A T tree) (src : V) (valid : Valid loc rows src state)
    {r : Reading tree} (seen : r ∈ (run loc rows layout lo hi bounds state).2) :
    let out := run loc rows layout lo hi bounds state
    ∃ o ∈ out.1.samples, o.reading = r ∧ Logged loc rows o out.1.book ∧ NativeSchedule.Positioned lo hi r := by
  let out := run loc rows layout lo hi bounds state
  obtain ⟨good,serial,chronology,view,count,archive⟩ := run_spec loc rows layout lo hi bounds state src valid
  have member : r ∈ out.1.samples.map Sample.reading := by
    rw [archive]
    exact List.mem_append_left _ (List.mem_reverse.mpr seen)
  obtain ⟨o,found,rfl⟩ := List.mem_map.mp member
  exact ⟨o,found,rfl,good.2 o found,view o.reading seen⟩


open ProxyCalendar.ObservedForest (barrier)

private theorem barrier_self {tree : MarkTree.Tree ℝ} (i : Site tree) : barrier i i = 0 := by
  induction i with
  | vertex => rfl
  | left _ ih => exact ih
  | right _ ih => exact ih

/-- Admission at the actual inherited LCA cut, paying the static backward
barrier of the observer and the queried ticket. This also covers a ticket
at the observer's own site. -/
theorem reading_deadline {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} {r : Reading tree}
    (position : NativeSchedule.Positioned lo hi r) (site : Site tree) {price : ℝ}
    (paid : price + barrier site r.address ≤ r.event.key) : (r.cut site).Admits price := by
  obtain ⟨_,a,b,cur,_,_,lookup,own,here⟩ := position
  rw [lookup]
  by_cases same : cur.site = site
  · rw [← same]
    apply (cur.cut cur.site).downward _ own
    simpa only [← here, ← same, barrier_self, add_zero] using paid
  · let frame := cur.encounter site same
    rw [frame.here]
    apply NativeCuts.deadline frame.cell frame.contains frame.earlier
    rwa [← frame.dueCharge, here]

/-- The writer's exact cut excludes the writer's time plus its directed
backward barrier. The distinct-site requirement is the actual LCA case. -/
theorem reading_writer_excluded {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} {r : Reading tree}
    (position : NativeSchedule.Positioned lo hi r) (site : Site tree) (distinct : r.address ≠ site) :
    ¬ (r.cut site).Admits (r.event.key + barrier r.address site) := by
  obtain ⟨_,a,b,cur,_,_,lookup,_,here⟩ := position
  let frame := cur.encounter site (fun h => distinct (here.symm.trans h))
  rw [lookup, frame.here, ← here, frame.writerCharge]
  exact NativeCuts.writer_excluded frame.cell frame.contains frame.earlier

omit [DecidableEq A] [DecidableEq T] in
/-- The numeric barrier test feeds admission of the literal gate used in the
archived sample, with root order handling completed earlier roots. -/
theorem gate_deadline {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    {lo : ℝ} {hi : Cut ℝ} {r : Reading tree} (position : NativeSchedule.Positioned lo hi r)
    {i : T} {price : ℝ≥0} (due : loc.ports.ticketRoot i < loc.ports.root ∨
      (loc.ports.ticketRoot i = loc.ports.root ∧ loc.ports.adjust i price +
        barrier (loc.address (loc.ports.ticket i)) r.address ≤ r.event.key)) :
    ClosedPhysicalRoot.gate loc.ports (cutsFor loc r.cut) r.event i price = true := by
  classical
  unfold ClosedPhysicalRoot.gate
  apply decide_eq_true
  rcases due with early | ⟨home, paid⟩
  · exact .inl early
  · exact .inr ⟨home,reading_deadline position _ paid⟩

omit [DecidableEq A] [DecidableEq T] in
/-- One paid bound at the allocated ticket sites suffices for predecessor
admission at every actual callback, even when nested node widths differ. -/
theorem gate_predecessor {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (nonnegative : ProxyCalendar.ObservedForest.Nonnegative tree)
    {lo : ℝ} {hi : Cut ℝ} {r : Reading tree} (position : NativeSchedule.Positioned lo hi r)
    {x y : T} {px py : ℝ≥0}
    (registered : loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
      (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
        loc.ports.adjust x px + barrier (loc.address (loc.ports.ticket x)) (loc.address (loc.ports.ticket y)) ≤
          loc.ports.adjust y py))
    (due : ClosedPhysicalRoot.gate loc.ports (cutsFor loc r.cut) r.event y py = true) :
    ClosedPhysicalRoot.gate loc.ports (cutsFor loc r.cut) r.event x px = true := by
  classical
  unfold ClosedPhysicalRoot.gate at due ⊢
  apply decide_eq_true
  rcases of_decide_eq_true due with before | ⟨atRoot, admitted⟩
  · exact .inl (registered.elim (fun head => head.trans before) (fun h => h.1.trans_lt before))
  · rcases registered with old | ⟨same, paid⟩
    · exact .inl (old.trans_eq atRoot)
    · obtain ⟨_,a,b,cur,_,_,lookup,_,_⟩ := position
      refine .inr ⟨same.trans atRoot,?_⟩
      unfold cutsFor at admitted ⊢
      rw [lookup] at admitted ⊢
      exact NativeCuts.predecessor_admission (cur.legView nonnegative _ _ _ _ paid) admitted


omit [DecidableEq A] in
/-- A selected tight raw dependency reaches an exact receipt in the actual
per-node native sample. The checked pre-bank contributes the original
entry writes and earlier relaxations. The trace supplies its own gate and
all enclosing LCA slices. -/
theorem logged_selected_receipt {n m : Nat} {es : OriginalSSSP.Edges n m}
    {mesh : LocalCopies.Mesh n} {mac : Fin m → Bool} {src : Fin n} {tree : MarkTree.Tree ℝ}
    (loc : Addressing A (LocalCopies.Copy n) tree)
    (business : List (PhysicalBusiness.Batch (ExecutionBridge.augmented es) (LocalCopies.Copy.site (n := n))))
    (nonnegative : ProxyCalendar.ObservedForest.Nonnegative tree)
    {lo : ℝ} {hi : Cut ℝ} {o : Sample A (LocalCopies.Copy n) tree} {book : Book A (LocalCopies.Copy n)}
    (logged : Logged loc (ExecutionBridge.rows es mesh mac business) o book)
    (positioned : NativeSchedule.Positioned lo hi o.reading)
    {seeds : LocalCopies.Copy n → Prop} {leg : LocalCopies.Copy n → ℝ≥0 → LocalCopies.Copy n → Prop}
    {writes : List (LocalCopies.Copy n × ℝ≥0)}
    (physical : ∀ {x w y}, leg x w y → ExecutionBridge.Tight es mesh mac src x w y)
    (old : RawRetirement.PhysicalState o.before.bank writes seeds leg (ExecutionBridge.truth es src))
    (issued : ∀ i, seeds i → ClosedPhysicalRoot.gate loc.ports (cutsFor loc o.reading.cut) o.reading.event i
      (ExecutionBridge.truth es src i) = true → (i, ExecutionBridge.truth es src i) ∈ writes)
    (mono : ∀ x, Monotone (loc.ports.adjust x))
    (price : ∀ {x w y}, leg x w y → loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
      (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
        loc.ports.adjust x (ExecutionBridge.truth es src x) +
          barrier (loc.address (loc.ports.ticket x)) (loc.address (loc.ports.ticket y)) ≤
          loc.ports.adjust y (ExecutionBridge.truth es src y)))
    {c : LocalCopies.Copy n} (path : RawRetirement.Protected seeds leg c)
    (due : ClosedPhysicalRoot.gate loc.ports (cutsFor loc o.reading.cut) o.reading.event c
      (ExecutionBridge.truth es src c) = true) : o.snapshot.bank.done c = some (ExecutionBridge.truth es src c) := by
  obtain ⟨_,a,b,cur,_,_,lookup,_,_⟩ := positioned
  rw [logged.passive]
  refine ExecutionBridge.selected_gate_receipt business loc.ports (cutsFor loc o.reading.cut)
    o.reading.event o.before cur nonnegative (loc.address ∘ loc.ports.ticket) physical old issued mono ?_ path due
  intro x w y edge
  rcases price edge with oldRoot | ⟨root, paid⟩
  · exact .inl oldRoot
  · exact .inr ⟨root, fun _ => ⟨lookup _,lookup _,paid⟩⟩

end UndirectedSSSP.NativePhysicalCalendar
