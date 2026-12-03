import NativeCutPatches

/-! Execute a compiled cut program on both priority views before running
the original callback. The same raw settlement and physical writer
buckets determine the archived book and local offers. -/

noncomputable section

namespace UndirectedSSSP.NativePatchedCallback

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut Clock)
open NativeCutPatches (Path Patch Advances applyPatch)
open NativePassiveDeltas (leaves position)
open NativePendingPriority (TaggedOrder Dual)
open NativePhysicalCalendar (Addressing cutsFor)
open PhysicalBusiness (GraphRows)
open ClosedPhysicalRoot (Book)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {tree : MarkTree.Tree ℝ} {A T V Id : Type*} {n : Nat} [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

def tag (loc : Addressing A T tree) (x : T) : Fin (leaves tree) :=
  position (loc.address (loc.ports.ticket x))

abbrev RoleAddresses (T : Type*) (n : Nat) := IndexedPassiveRetirement.Addressing T n

private def roster (addr : RoleAddresses T n) : List T :=
  (List.finRange n).map addr.decode

omit [DecidableEq T] in
private theorem in_roster (addr : RoleAddresses T n) (x : T) : x ∈ roster addr :=
  List.mem_map.mpr ⟨addr.slot x,List.mem_finRange _,addr.decode_slot x⟩

structure Setup (loc : Addressing A T tree) (rows : GraphRows g point) (n : Nat) where
  addr : RoleAddresses T n
  raw : IndexedPassiveRetirement.TicketOrder T
  raw_exact : raw.entries.toList = rows.tickets
  tags : TaggedOrder T (leaves tree)
  tags_exact : tags = NativePendingPriority.compileTags addr (tag loc) (roster addr)

/-- Keep the original raw tie ordering and compile the independent
tag-order offsets once for this physical placement. -/
def setup (loc : Addressing A T tree) (rows : GraphRows g point) (addr : RoleAddresses T n) :
    Setup loc rows n :=
  ⟨addr,IndexedPassiveRetirement.ticketOrder addr rows.tickets,
    List.toList_toArray,NativePendingPriority.compileTags addr (tag loc) (roster addr),rfl⟩

structure Word (tree : MarkTree.Tree ℝ) where
  patch : Patch
  positive : patch.lower<patch.upper
  bounded : patch.upper≤leaves tree

def Word.lower (p : Word tree) : Fin (leaves tree+1) := ⟨p.patch.lower,by have := p.positive; have := p.bounded; omega⟩
def Word.upper (p : Word tree) : Fin (leaves tree+1) := ⟨p.patch.upper,by have := p.bounded; omega⟩

def commands (path : Path tree) : List (Word tree) :=
  path.patches.attach.map fun item =>
    let bound := (path.tiled 0).bounds item.val item.property
    ⟨item.val,bound.2.1,by simpa only [Nat.zero_add] using bound.2.2⟩

@[simp] theorem commands_patches (path : Path tree) : (commands path).map Word.patch = path.patches := by
  simp [commands,List.map_map,Function.comp_def]

variable {loc : Addressing A T tree} {rows : GraphRows g point}

/-- A proof of state coherence uses the actual root's cut map. The native
gate ignores the callback identifier until delivery. -/
abbrev Good (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (cuts : Site tree → Cut ℝ)
    (fire : Fire) (s : Dual T n) : Prop :=
  s.Good compare cfg.addr cfg.raw cfg.tags.order loc.ports (cutsFor loc cuts) fire

def moveOne (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (word : Word tree) (before : Site tree → Cut ℝ) (s : Dual T n) : Dual T n :=
  let span := cfg.tags.window word.lower word.upper
  NativePendingPriority.advanceScope compare cfg.addr cfg.raw cfg.tags.order loc.ports
    (cutsFor loc (applyPatch word.patch before)) word.patch.cut span.1 span.2 fire s

omit [DecidableEq T] in
theorem moveOne_valid (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (word : Word tree) (before : Site tree → Cut ℝ) (s : Dual T n)
    (valid : Good cfg compare before fire s)
    (step : ∀ site, word.patch.Contains (NativePassiveDeltas.ordinal site) →
      (before site).Included word.patch.cut) :
    Good cfg compare (applyPatch word.patch before) fire (moveOne cfg compare fire word before s) := by
  let span := cfg.tags.window word.lower word.upper
  have certificate : NativePendingPriority.Scope loc.ports cfg.tags.order (cutsFor loc before)
      (cutsFor loc (applyPatch word.patch before)) word.patch.cut span.1 span.2 := by
    dsimp only [span]
    rw [cfg.tags_exact]
    exact NativeCutPatches.scope_of_patch cfg.addr loc (roster cfg.addr) (fun x _ => in_roster cfg.addr x)
      before word.patch word.positive word.bounded step
  exact NativePendingPriority.advanceScope_valid compare cfg.addr cfg.raw cfg.tags.order loc.ports
    (cutsFor loc before) (cutsFor loc (applyPatch word.patch before)) word.patch.cut span.1 span.2
    fire fire s certificate valid.1 valid.2

omit [DecidableEq T] in
private theorem moveOne_store (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (word : Word tree) (before : Site tree → Cut ℝ) (s : Dual T n) :
    (moveOne cfg compare fire word before s).raw.store = s.raw.store := rfl

def applyWords (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire) :
    List (Word tree) → (Site tree → Cut ℝ) → Dual T n → Dual T n
  | [],_,s => s
  | word::tail,before,s =>
    let next := moveOne cfg compare fire word before s
    applyWords cfg compare fire tail (applyPatch word.patch before) next

omit [DecidableEq T] in
theorem applyWords_valid (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (words : List (Word tree)) (before after : Site tree → Cut ℝ) (s : Dual T n)
    (valid : Good cfg compare before fire s) (advances : Advances before (words.map Word.patch) after) :
    let result := applyWords cfg compare fire words before s
    Good cfg compare after fire result ∧ result.raw.store = s.raw.store := by
  induction words generalizing before after s with
  | nil =>
    cases advances
    exact ⟨valid,rfl⟩
  | cons word tail ih =>
    cases advances with
    | next allowed more =>
      let next := moveOne cfg compare fire word before s
      have stable := moveOne_valid cfg compare fire word before s valid allowed
      have continued := ih (applyPatch word.patch before) after next stable more
      exact ⟨continued.1,continued.2.trans (moveOne_store cfg compare fire word before s)⟩

structure Result (A T : Type*) (n : Nat) where
  book : Book A T
  offers : List (WindowExhaustion.Offer A)
  dual : Dual T n

/-- Apply the real callback's new cut, settle the raw tournament, execute
one selected physical delivery, then update both priority views from
that delivery's actual receipt destinations. -/
def work {a r : Nat} (cfg : Setup loc rows n) (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (before : Site tree → Cut ℝ) (path : Path tree)
    (state : Dual T n) (handle : A) (key : ℝ) (book : Book A T) : Result A T n :=
  let fire := ClosedPhysicalRoot.event loc.ports handle key book.next
  let cuts := cutsFor loc path.cuts
  let arrived := applyWords cfg compare fire (commands path) before state
  let closed := arrived.settle compare cfg.addr cfg.raw cfg.tags.order loc.ports cuts fire
    rows.internal rows.tickets.length
  let snapshot := {book.physical with bank := closed.raw.store.view cfg.addr}
  let delivered := NativePassiveDeltas.deliver cfg.addr dispatch handle fire snapshot
    (fun y => cuts (loc.ports.destination y)) closed.raw.store
  let accepted := closed.receive compare cfg.addr cfg.raw cfg.tags.order loc.ports cuts fire delivered
  let log := delivered.physical.2.map (ScalarExecution.Proposal.written fire)
  let localOffers := delivered.physical.2.filter (fun q => q.target.root == loc.ports.root)
  ⟨⟨delivered.physical.1,book.next+1,(handle,fire)::book.events,log++book.offers,(fire,snapshot)::book.samples⟩,
    localOffers.map (fun q => ⟨loc.ports.destination q.target,q.scalar,q.frontier.endpoint⟩),accepted⟩

theorem work_exact {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (before : Site tree → Cut ℝ) (path : Path tree)
    (state : Dual T n) (handle : A) (key : ℝ) (book : Book A T)
    (valid : Good cfg compare before (ClosedPhysicalRoot.event loc.ports handle key book.next) state)
    (bank : state.raw.store.view cfg.addr = book.physical.bank)
    (advance : Advances before path.patches path.cuts) :
    let fire := ClosedPhysicalRoot.event loc.ports handle key book.next
    let result := work cfg dispatch compare before path state handle key book
    (result.book,result.offers) = ClosedPhysicalRoot.work loc.ports rows (cutsFor loc path.cuts) handle key book ∧
      Good cfg compare path.cuts fire result.dual ∧
      result.dual.raw.store.view cfg.addr = result.book.physical.bank := by
  let fire := ClosedPhysicalRoot.event loc.ports handle key book.next
  let cuts := cutsFor loc path.cuts
  let arrived := applyWords cfg compare fire (commands path) before state
  let closed := arrived.settle compare cfg.addr cfg.raw cfg.tags.order loc.ports cuts fire
    rows.internal rows.tickets.length
  let snapshot := {book.physical with bank := closed.raw.store.view cfg.addr}
  let front := fun y => cuts (loc.ports.destination y)
  let delivered := NativePassiveDeltas.deliver cfg.addr dispatch handle fire snapshot front closed.raw.store
  have monotone : Advances before ((commands path).map Word.patch) path.cuts := by
    simpa only [commands_patches] using advance
  have step := applyWords_valid cfg compare fire (commands path) before path.cuts state valid monotone
  have sameBank : arrived.raw.store.view cfg.addr = book.physical.bank :=
    (congrArg (IndexedPassiveRetirement.Storage.view cfg.addr) step.2).trans bank
  obtain ⟨closedBank,closedGood⟩ := NativePendingPriority.Dual.settle_exact compare cfg.addr cfg.raw cfg.tags.order
    loc.ports cuts fire rows.internal rows.tickets.length arrived step.1
  have snapshotExact : snapshot = rows.passive (ClosedPhysicalRoot.gate loc.ports cuts) fire book.physical := by
    unfold PhysicalBusiness.GraphRows.passive
    change {book.physical with bank := closed.raw.store.view cfg.addr} = _
    rw [closedBank,cfg.raw_exact,sameBank]
  have sent := NativePassiveDeltas.deliver_exact cfg.addr dispatch handle key book.next snapshot front closed.raw.store rfl
  refine ⟨?_,?_,?_⟩
  · have output : delivered.physical = rows.deliver fire front snapshot := sent.physical
    unfold work ClosedPhysicalRoot.work
    change ((⟨delivered.physical.1,book.next+1,(handle,fire)::book.events,
        delivered.physical.2.map (ScalarExecution.Proposal.written fire)++book.offers,(fire,snapshot)::book.samples⟩ : Book A T),
      (delivered.physical.2.filter (fun q => q.target.root == loc.ports.root)).map
        (fun q => (⟨loc.ports.destination q.target,q.scalar,q.frontier.endpoint⟩ : WindowExhaustion.Offer A))) = _
    rw [output,snapshotExact]
  · exact NativePendingPriority.Dual.receive_good compare cfg.addr cfg.raw cfg.tags.order loc.ports cuts fire
      closed sent rfl closedGood
  · exact sent.valid


/-- A pair in the actual enriched traversal supplies the monotone patch
certificate needed by the physical callback. Empty intervening visits
and visits in a different native cell require no special case here. -/
theorem work_after_visit {σ : Type*} {lo : ℝ} {hi : Cut ℝ} {a r : Nat}
    (cfg : Setup loc rows n) (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (plan : NativeSchedule.Plan σ tree lo hi) (index : NativeCutPatches.Index tree)
    (serial : Nat) (original : σ)
    (oldVisit visit : NativeCutPatches.Visit tree) (priorVisits between suffix : List (NativeCutPatches.Visit tree))
    (fired : (NativeCutPatches.run plan index serial original).2 = priorVisits ++ oldVisit :: (between ++ visit :: suffix))
    (state : Dual T n) (handle : A) (book : Book A T)
    (valid : Good cfg compare oldVisit.path.cuts
      (ClosedPhysicalRoot.event loc.ports handle visit.event.key book.next) state)
    (bank : state.raw.store.view cfg.addr = book.physical.bank) :
    let fire := ClosedPhysicalRoot.event loc.ports handle visit.event.key book.next
    let result := work cfg dispatch compare oldVisit.path.cuts visit.path state handle visit.event.key book
    (result.book,result.offers) =
      ClosedPhysicalRoot.work loc.ports rows (cutsFor loc visit.path.cuts) handle visit.event.key book ∧
      Good cfg compare visit.path.cuts fire result.dual ∧
      result.dual.raw.store.view cfg.addr = result.book.physical.bank := by
  have calendar := NativeCutPatches.run_advances plan index serial original
  rw [fired] at calendar
  have realTail := (List.pairwise_append.mp calendar).2.1
  have advances := (List.pairwise_cons.mp realTail).1 visit
    (List.mem_append_right _ (List.mem_cons_self ..))
  exact work_exact cfg dispatch compare oldVisit.path.cuts visit.path state handle visit.event.key book valid bank advances


/-- The scalar machine and its typed samples, with the passive cursor
retained between leaf callbacks. -/
structure State (A T : Type*) (tree : MarkTree.Tree ℝ) (n : Nat) where
  control : NativePhysicalCalendar.State A T tree
  cuts : Site tree → Cut ℝ
  dual : Dual T n

def initial (cfg : Setup loc rows n) (compare : DecidableLE ℝ)
    (state : NativePhysicalCalendar.State A T tree) (floor : Cut ℝ) (fire : Fire) : State A T tree n :=
  let cuts := fun _ : Site tree => floor
  let store := IndexedPassiveRetirement.Storage.load cfg.addr state.book.physical.bank
  ⟨state,cuts,Dual.initial compare cfg.addr cfg.raw cfg.tags.order loc.ports (cutsFor loc cuts) fire store⟩

omit [DecidableEq T] in
theorem initial_good (cfg : Setup loc rows n) (compare : DecidableLE ℝ)
    (state : NativePhysicalCalendar.State A T tree) (floor : Cut ℝ) (fire : Fire) :
    let cursor := initial cfg compare state floor fire
    Good cfg compare cursor.cuts fire cursor.dual ∧ cursor.dual.raw.store.view cfg.addr = state.book.physical.bank :=
  ⟨Dual.initial_good compare cfg.addr cfg.raw cfg.tags.order loc.ports _ fire _,
    IndexedPassiveRetirement.Storage.load_view cfg.addr state.book.physical.bank⟩

section ScalarMachine

variable [DecidableEq A]

/-- Apply an issued native leaf with the patched physical transaction.
The scalar machine consumes its already indexed local offers normally. -/
def act {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (path : Path tree) (handle : A) (fire : Fire)
    (s : State A T tree n) : State A T tree n :=
  let committed := work cfg dispatch compare s.cuts path s.dual handle fire.key s.control.book
  let entry := committed.book.samples.head (by simp [committed,work])
  let reading : NativeSchedule.Reading tree := ⟨entry.1,path.site,path.cuts⟩
  let next := {s.control.machine with
    body := committed.book
    finished := fun a => a == handle || s.control.machine.finished a}
  ⟨⟨committed.offers.foldl WindowExhaustion.update next,
    ⟨handle,reading,s.control.book.physical,entry.2⟩::s.control.samples⟩,path.cuts,committed.dual⟩

theorem act_exact {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (path : Path tree) (handle : A) (fire : Fire)
    (s : State A T tree n)
    (valid : Good cfg compare s.cuts fire s.dual)
    (bank : s.dual.raw.store.view cfg.addr = s.control.book.physical.bank)
    (advance : Advances s.cuts path.patches path.cuts) :
    let result := act cfg dispatch compare path handle fire s
    result.control = NativePhysicalCalendar.act loc rows path.site handle path.cuts fire s.control ∧
      Good cfg compare result.cuts fire result.dual ∧
      result.dual.raw.store.view cfg.addr = result.control.book.physical.bank := by
  have issued := work_exact cfg dispatch compare s.cuts path s.dual handle fire.key s.control.book valid bank advance
  let result := work cfg dispatch compare s.cuts path s.dual handle fire.key s.control.book
  have same := issued.1
  change (result.book,result.offers) =
    ClosedPhysicalRoot.work loc.ports rows (cutsFor loc path.cuts) handle fire.key s.control.book at same
  have projected : (act cfg dispatch compare path handle fire s).control =
      NativePhysicalCalendar.act loc rows path.site handle path.cuts fire s.control := by
    simp only [act,NativePhysicalCalendar.act,← same]
    rfl
  refine ⟨projected,issued.2.1,?_⟩
  rw [projected,NativePhysicalCalendar.act_book,← same]
  exact issued.2.2

end ScalarMachine

end UndirectedSSSP.NativePatchedCallback
