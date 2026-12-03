import NativePatchedCallback
import GlobalCost

/-! Measure the actual scoped queries and direct point refreshes of the
dual priority state. The logarithmic factor is the size of the board
used by that operation, independently of the full role table. -/

noncomputable section

namespace UndirectedSSSP.NativePatchedCost

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut Clock)
open IndexedPassiveRetirement (Addressing Cursor TicketOrder Tournament)
open NativePendingPriority (Dual)
open ClosedPhysicalRoot (Ports)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T : Type*} {n : Nat}

def pathVisits {D : Type*} (i : Nat) : Tournament T D → Nat
  | .leaf _ => 1
  | .node half _ left right =>
    1 + if i<half then pathVisits i left else pathVisits (i-half) right

theorem raw_path_visits {D : Type*} [Hardening.Length D] [DecidableLE D]
    {entries : Nat → Option (T × D)} {height : Nat} {tree : Tournament T D}
    (valid : IndexedPassiveRetirement.Fits entries height tree) (i : Nat) :
    pathVisits i tree = height+1 := by
  induction valid generalizing i with
  | leaf => rfl
  | branch left right il ir =>
    simp only [IndexedPassiveRetirement.join,pathVisits]
    split
    · rw [il]; omega
    · rw [ir]; omega

theorem pending_path_visits {compare : DecidableLE ℝ}
    {entries : Nat → Option (T × ℝ)} {height : Nat} {tree : NativePendingPriority.Tree T}
    (valid : NativePendingPriority.Fits compare entries height tree) (i : Nat) :
    pathVisits i tree = height+1 := by
  induction valid generalizing i with
  | leaf => rfl
  | node left right il ir =>
    simp only [NativePendingPriority.join,pathVisits]
    split
    · rw [il]; omega
    · rw [ir]; omega

/-- Count the physical positions refreshed by the actual receiver list.
This includes repeated writes or several positions of a duplicated role. -/
def positions (order : TicketOrder T) (touched : List T) : Nat :=
  touched.foldl (fun spent t => spent+(order.positions t).length) 0

private theorem position_fold (order : TicketOrder T) (touched : List T) (start : Nat) :
    touched.foldl (fun spent t => spent+(order.positions t).length) start =
      start+positions order touched := by
  induction touched generalizing start with
  | nil => simp [positions]
  | cons first rest ih =>
    simp only [List.foldl_cons,positions,Nat.zero_add] at *
    rw [ih (start+(order.positions first).length),ih ((order.positions first).length)]
    omega

theorem positions_le (order : TicketOrder T) (touched : List T) (copies : Nat)
    (has : ∀ t∈touched, (order.positions t).length≤copies) :
    positions order touched ≤ touched.length*copies := by
  induction touched with
  | nil => simp [positions]
  | cons first rest ih =>
    have firstBound := has first List.mem_cons_self
    have laterBound := ih (fun t member => has t (List.mem_cons_of_mem _ member))
    unfold positions
    simp only [List.foldl_cons,List.length_cons,Nat.zero_add,Nat.add_mul,Nat.one_mul]
    rw [position_fold]
    omega

structure Traffic where
  queries : Nat
  emitted : Nat
  probes : Nat
  rawPoints : Nat
  pendingPoints : Nat

def Traffic.zero : Traffic := ⟨0,0,0,0,0⟩

def Traffic.add (x y : Traffic) : Traffic :=
  ⟨x.queries+y.queries,x.emitted+y.emitted,x.probes+y.probes,x.rawPoints+y.rawPoints,x.pendingPoints+y.pendingPoints⟩

def Traffic.units (x : Traffic) : Nat :=
  x.queries+x.emitted+x.rawPoints+x.pendingPoints

/-- One unit per scope, emitted address and position lookup, plus the
measured pending probes and the cached paths that are rewritten. -/
def Traffic.work (x : Traffic) (rawHeight pendingHeight : Nat) : Nat :=
  x.units+x.probes+x.rawPoints*(rawHeight+1)+x.pendingPoints*(pendingHeight+1)

structure Measured (T : Type*) (n : Nat) where
  state : Dual T n
  traffic : Traffic

/-- The checked target interval is queried once. Its concrete result is
used both for measurement and for changing the two priority boards. -/
def advance (compare : DecidableLE ℝ) (addr : Addressing T n) (raw pending : TicketOrder T)
    (ports : Ports A T) (next : A → Cut ℝ) (cut : Cut ℝ) (lo hi : Nat) (fire : Fire) (state : Dual T n) :
    Measured T n :=
  let actual := NativePendingPriority.query compare cut lo hi 0 state.pending
  let moved := actual.entries.map (fun p => p.2.1)
  let price := NativePendingPriority.pendingPrice compare ports next (state.raw.store.view addr)
  ⟨⟨Cursor.reseed addr raw (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate ports next fire⟩)
      state.raw state.raw.store moved,
      NativePendingPriority.rekey compare pending price moved state.pending⟩,
    ⟨1,actual.entries.length,actual.visited,positions raw moved,positions pending moved⟩⟩

theorem advance_projection (compare : DecidableLE ℝ) (addr : Addressing T n) (raw pending : TicketOrder T)
    (ports : Ports A T) (next : A → Cut ℝ) (cut : Cut ℝ) (lo hi : Nat) (fire : Fire) (state : Dual T n) :
    (advance compare addr raw pending ports next cut lo hi fire state).state =
      NativePendingPriority.advanceScope compare addr raw pending ports next cut lo hi fire state := rfl

def Traffic.Bounded (x : Traffic) (pendingHeight : Nat) : Prop :=
  x.probes ≤ x.queries+2*pendingHeight*(x.emitted+2*x.queries)

theorem advance_count (compare : DecidableLE ℝ) (addr : Addressing T n) (raw pending : TicketOrder T)
    (ports : Ports A T) (before next : A → Cut ℝ) (cut : Cut ℝ) (lo hi : Nat)
    (fire : Fire) (state : Dual T n)
    (valid : NativePendingPriority.Valid compare pending
      (NativePendingPriority.pendingPrice compare ports before (state.raw.store.view addr)) state.pending) :
    (advance compare addr raw pending ports next cut lo hi fire state).traffic.Bounded pending.height := by
  let result := NativePendingPriority.query compare cut lo hi 0 state.pending
  have charged := NativePendingPriority.query_count valid cut lo hi 0
  have bound (a b c : Nat) : NativePendingPriority.boundaries a b c (2^pending.height) ≤ 2 := by
    change (if c<a ∧ a<c+2^pending.height then 1 else 0) +
      (if c<b ∧ b<c+2^pending.height then 1 else 0) ≤ 2
    split <;> split <;> omega
  have extend := Nat.mul_le_mul_left (2*pending.height)
    (Nat.add_le_add_left (bound lo hi 0) result.entries.length)
  exact charged.trans (Nat.add_le_add_left extend 1)

theorem Traffic.add_bounded {x y : Traffic} {height : Nat}
    (left : x.Bounded height) (right : y.Bounded height) : (x.add y).Bounded height := by
  unfold Traffic.Bounded at left right
  change x.probes+y.probes ≤ x.queries+y.queries +
    2*height*(x.emitted+y.emitted+2*(x.queries+y.queries))
  calc
    _ ≤ x.queries+2*height*(x.emitted+2*x.queries) +
        (y.queries+2*height*(y.emitted+2*y.queries)) := Nat.add_le_add left right
    _ = _ := by ring

theorem work_bound (x : Traffic) (raw pending : Nat) (cert : x.Bounded pending) :
    x.work raw pending ≤ 8*(max raw pending+1)*x.units := by
  let scale := max raw pending+1
  have hr : raw ≤ max raw pending := Nat.le_max_left _ _
  have hp : pending ≤ max raw pending := Nat.le_max_right _ _
  have patch : 2+4*pending ≤ 8*scale := by dsimp [scale]; omega
  have emit : 1+2*pending ≤ 8*scale := by dsimp [scale]; omega
  have rawEdits : raw+2 ≤ 8*scale := by dsimp [scale]; omega
  have pendingEdits : pending+2 ≤ 8*scale := by dsimp [scale]; omega
  calc
    x.work raw pending ≤ x.units+(x.queries+2*pending*(x.emitted+2*x.queries))+
        x.rawPoints*(raw+1)+x.pendingPoints*(pending+1) := by
      unfold Traffic.work Traffic.Bounded at *
      omega
    _ = (2+4*pending)*x.queries+(1+2*pending)*x.emitted+
        (raw+2)*x.rawPoints+(pending+2)*x.pendingPoints := by unfold Traffic.units; ring
    _ ≤ (8*scale)*x.queries+(8*scale)*x.emitted+(8*scale)*x.rawPoints+(8*scale)*x.pendingPoints :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ patch) (Nat.mul_le_mul_right _ emit))
        (Nat.mul_le_mul_right _ rawEdits)) (Nat.mul_le_mul_right _ pendingEdits)
    _ = _ := by unfold Traffic.units; dsimp [scale]; ring

theorem board_height (input factor : Nat) (order : TicketOrder T)
    (small : order.entries.size≤factor*Accounting.blockSize input) :
    order.height+1 ≤ (2+Accounting.bits (factor+2))*Accounting.L input := by
  have log := LocalCosts.bits_mono (small.trans (Nat.le_add_left _ 2))
  have bound := SSSP.OrderedGrouping.Costs.multiplicity_bits input factor
  change order.height ≤ Accounting.bits (2+factor*Accounting.blockSize input) at log
  have positive : 1≤Accounting.L input := Accounting.iter_pos 4 input
  have product := Nat.mul_le_mul_left (1+Accounting.bits (factor+2)) positive
  rw [Nat.mul_one] at product
  calc
    order.height+1 ≤ Accounting.L input+(1+Accounting.bits (factor+2)) := by omega
    _ ≤ Accounting.L input+(1+Accounting.bits (factor+2))*Accounting.L input :=
      Nat.add_le_add_left product _
    _ = _ := by ring

/-- Local board occupancy, rather than ambient address capacity,
controls the factor in every priority operation. -/
theorem local_work (input factor : Nat) (raw pending : TicketOrder T) (x : Traffic)
    (rawSmall : raw.entries.size≤factor*Accounting.blockSize input)
    (pendingSmall : pending.entries.size≤factor*Accounting.blockSize input)
    (cert : x.Bounded pending.height) :
    x.work raw.height pending.height ≤
      (8*(2+Accounting.bits (factor+2)))*Accounting.L input*x.units := by
  have h : max raw.height pending.height+1 ≤ (2+Accounting.bits (factor+2))*Accounting.L input := by
    rcases Nat.le_total raw.height pending.height with le | le
    · rw [max_eq_right le]; exact board_height input factor pending pendingSmall
    · rw [max_eq_left le]; exact board_height input factor raw rawSmall
  refine (work_bound x raw.height pending.height cert).trans ?_
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right x.units (Nat.mul_le_mul_left 8 h)


section Callback

open NativePhysicalCalendar (cutsFor)
open NativePatchedCallback (Setup Word Good)
open NativeCutPatches (Advances applyPatch Path)

variable {tree : MarkTree.Tree ℝ} {V Id : Type*} [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
variable {loc : NativePhysicalCalendar.Addressing A T tree} {rows : PhysicalBusiness.GraphRows g point}

def move (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (word : Word tree) (before : Site tree → Cut ℝ) (s : Dual T n) : Measured T n :=
  let scope := cfg.tags.window word.lower word.upper
  advance compare cfg.addr cfg.raw cfg.tags.order loc.ports (cutsFor loc (applyPatch word.patch before))
    word.patch.cut scope.1 scope.2 fire s

omit [DecidableEq T] in
@[simp] theorem move_projection (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (word : Word tree) (before : Site tree → Cut ℝ) (s : Dual T n) :
    (move cfg compare fire word before s).state = NativePatchedCallback.moveOne cfg compare fire word before s := rfl

def applyWords (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire) :
    List (Word tree) → (Site tree → Cut ℝ) → Dual T n → Measured T n
  | [],_,s => ⟨s,Traffic.zero⟩
  | word::later,before,s =>
    let first := move cfg compare fire word before s
    let rest := applyWords cfg compare fire later (applyPatch word.patch before) first.state
    ⟨rest.state,first.traffic.add rest.traffic⟩

omit [DecidableEq T] in
@[simp] theorem applyWords_projection (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (words : List (Word tree)) (before : Site tree → Cut ℝ) (s : Dual T n) :
    (applyWords cfg compare fire words before s).state = NativePatchedCallback.applyWords cfg compare fire words before s := by
  induction words generalizing before s with
  | nil => rfl
  | cons word rest ih => simp only [applyWords,NativePatchedCallback.applyWords,ih,move_projection]

omit [DecidableEq T] in
theorem applyWords_count (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (fire : Fire)
    (words : List (Word tree)) (before after : Site tree → Cut ℝ) (s : Dual T n)
    (valid : Good cfg compare before fire s) (advances : Advances before (words.map Word.patch) after) :
    (applyWords cfg compare fire words before s).traffic.Bounded cfg.tags.order.height := by
  induction words generalizing before after s with
  | nil => simp [applyWords,Traffic.zero,Traffic.Bounded]
  | cons word tail ih =>
    cases advances with
    | next allowed more =>
      have first := advance_count compare cfg.addr cfg.raw cfg.tags.order loc.ports (cutsFor loc before)
        (cutsFor loc (applyPatch word.patch before)) word.patch.cut
        (cfg.tags.window word.lower word.upper).1 (cfg.tags.window word.lower word.upper).2 fire s valid.2
      have good := NativePatchedCallback.moveOne_valid cfg compare fire word before s valid allowed
      have later := ih (applyPatch word.patch before) after (move cfg compare fire word before s).state
        (by simpa only [move_projection] using good) more
      exact Traffic.add_bounded first later

def settle (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (cuts : Site tree → Cut ℝ)
    (fire : Fire) (state : Dual T n) : Measured T n :=
  let touched := NativePendingPriority.runTracked cfg.addr cfg.raw
    (RawRetirement.InCut ⟨[],ClosedPhysicalRoot.gate loc.ports (cutsFor loc cuts) fire⟩)
    rows.internal rows.tickets.length ⟨state.raw,[]⟩
  let repriced := NativePendingPriority.pendingPrice compare loc.ports (cutsFor loc cuts)
    (touched.cursor.store.view cfg.addr)
  ⟨⟨touched.cursor,NativePendingPriority.rekey compare cfg.tags.order repriced touched.touched state.pending⟩,
    ⟨0,0,0,positions cfg.raw touched.touched,positions cfg.tags.order touched.touched⟩⟩

omit [DecidableEq T] in
@[simp] theorem settle_projection (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (cuts : Site tree → Cut ℝ)
    (fire : Fire) (state : Dual T n) :
    (settle cfg compare cuts fire state).state =
      state.settle compare cfg.addr cfg.raw cfg.tags.order loc.ports (cutsFor loc cuts) fire
        rows.internal rows.tickets.length := rfl

def receive (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (cuts : Site tree → Cut ℝ)
    (fire : Fire) (state : Dual T n) (delivered : NativePassiveDeltas.Delivery T n) : Measured T n :=
  ⟨state.receive compare cfg.addr cfg.raw cfg.tags.order loc.ports (cutsFor loc cuts) fire delivered,
    ⟨0,0,0,positions cfg.raw delivered.receipts,positions cfg.tags.order delivered.receipts⟩⟩

structure Callback (A T : Type*) (n : Nat) where
  result : NativePatchedCallback.Result A T n
  traffic : Traffic

/-- Measure the passive priority portion of the actual callback. These
counters use the queries, retirements and deliveries already performed. -/
def work {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (before : Site tree → Cut ℝ) (path : Path tree)
    (state : Dual T n) (handle : A) (key : ℝ) (book : ClosedPhysicalRoot.Book A T) : Callback A T n :=
  let fire := ClosedPhysicalRoot.event loc.ports handle key book.next
  let cuts := cutsFor loc path.cuts
  let arrived := applyWords cfg compare fire (NativePatchedCallback.commands path) before state
  let closed := settle cfg compare path.cuts fire arrived.state
  let snapshot := {book.physical with bank := closed.state.raw.store.view cfg.addr}
  let delivered := NativePassiveDeltas.deliver cfg.addr dispatch handle fire snapshot
    (fun y => cuts (loc.ports.destination y)) closed.state.raw.store
  let accepted := receive cfg compare path.cuts fire closed.state delivered
  let log := delivered.physical.2.map (ScalarExecution.Proposal.written fire)
  let localOffers := delivered.physical.2.filter (fun q => q.target.root == loc.ports.root)
  ⟨⟨⟨delivered.physical.1,book.next+1,(handle,fire)::book.events,log++book.offers,(fire,snapshot)::book.samples⟩,
    localOffers.map (fun q => ⟨loc.ports.destination q.target,q.scalar,q.frontier.endpoint⟩),accepted.state⟩,
    arrived.traffic.add (closed.traffic.add accepted.traffic)⟩

theorem work_projection {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (before : Site tree → Cut ℝ) (path : Path tree)
    (state : Dual T n) (handle : A) (key : ℝ) (book : ClosedPhysicalRoot.Book A T) :
    (work cfg dispatch compare before path state handle key book).result =
      NativePatchedCallback.work cfg dispatch compare before path state handle key book := by
  simp only [work,NativePatchedCallback.work,applyWords_projection,settle_projection,receive]

theorem work_count {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (before : Site tree → Cut ℝ) (path : Path tree)
    (state : Dual T n) (handle : A) (key : ℝ) (book : ClosedPhysicalRoot.Book A T)
    (valid : Good cfg compare before (ClosedPhysicalRoot.event loc.ports handle key book.next) state)
    (changes : Advances before path.patches path.cuts) :
    (work cfg dispatch compare before path state handle key book).traffic.Bounded cfg.tags.order.height := by
  have commands : Advances before ((NativePatchedCallback.commands path).map Word.patch) path.cuts := by
    simpa only [NativePatchedCallback.commands_patches] using changes
  have patches := applyWords_count cfg compare _ (NativePatchedCallback.commands path) before path.cuts state valid commands
  apply Traffic.add_bounded patches
  apply Traffic.add_bounded <;> simp [Traffic.Bounded,settle,receive]

theorem callback_local_work {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r)
    (compare : DecidableLE ℝ) (before : Site tree → Cut ℝ) (path : Path tree)
    (state : Dual T n) (handle : A) (key : ℝ) (book : ClosedPhysicalRoot.Book A T)
    (valid : Good cfg compare before (ClosedPhysicalRoot.event loc.ports handle key book.next) state)
    (changes : Advances before path.patches path.cuts)
    (input factor : Nat) (rawSmall : cfg.raw.entries.size≤factor*Accounting.blockSize input)
    (pendingSmall : cfg.tags.order.entries.size≤factor*Accounting.blockSize input) :
    let traffic := (work cfg dispatch compare before path state handle key book).traffic
    traffic.work cfg.raw.height cfg.tags.order.height ≤
      (8*(2+Accounting.bits (factor+2)))*Accounting.L input*traffic.units :=
  local_work input factor cfg.raw cfg.tags.order _ rawSmall pendingSmall
    (work_count cfg dispatch compare before path state handle key book valid changes)

end Callback

end UndirectedSSSP.NativePatchedCost
