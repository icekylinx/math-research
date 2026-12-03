import BusinessIndex
import NativeRootLayout

/-! One prepared business table for all leaves of a native calendar. A
registered handle can carry its ready slot directly, independently of the
real-valued key and the callback serial. -/

noncomputable section

namespace UndirectedSSSP.IndexedNativeCalendar

open scoped NNReal
open NativeCuts (Cut Clock)
open NativeSchedule (Plan Layout Reading lowerCut)
open ProxyCalendar (Fire)
open MarkTree (Site)
open ClosedPhysicalRoot (Book Ports)
open NativePhysicalCalendar (Addressing Sample State cutsFor)
open PhysicalBusiness (Body GraphRows)
open OriginalOutput (Graph)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
  {g : Graph V ℝ≥0 Id} {point : T → V}

def templateSignal (ports : Ports A T) (handle : A) : Option BusinessIndex.Signal :=
  BusinessIndex.fireSignal {ports.template handle with root := ports.root}

/-- The prepared table can be shared by all callbacks using these ports.
Each handle comes with its two native bucket addresses. The agreement
fields are checked once by the caller or the finite compiler below. -/
structure Dispatch (ports : Ports A T) (rows : GraphRows g point) (a r : Nat) where
  numbering : BusinessIndex.ReadyNumbering r
  coverage : BusinessIndex.ReadyCoverage numbering rows.batches
  table : BusinessIndex.Table g point a r
  registered : table = BusinessIndex.build a numbering rows.batches
  physical : A → Fin a
  ready : A → Option (Fin r)
  physical_agrees : ∀ h, (ports.template h).address = (physical h).val
  ready_agrees : ∀ h, ready h = (templateSignal ports h).bind numbering.number

/-- A finite layout pays for ready-directory lookup during setup. Every
callback thereafter reads its pre-numbered slot from this direct vector. -/
def prepareFinite {size a : Nat} (ports : Ports (Fin size) T) (rows : GraphRows g point)
    (bounded : ∀ h, (ports.template h).address<a) :
    Dispatch ports rows a rows.batches.length := by
  let numbering := BusinessIndex.numberReady rows.batches
  let slots : Vector (Option (Fin rows.batches.length)) size :=
    Vector.ofFn (fun h => (templateSignal ports h).bind numbering.number)
  refine ⟨numbering,BusinessIndex.numbered_ready_coverage _,BusinessIndex.build a numbering rows.batches,
    rfl,fun h => ⟨(ports.template h).address,bounded h⟩,fun h => slots.get h,fun _ => rfl,?_⟩
  intro h
  exact Vector.getElem_ofFn h.isLt

private def atReady {a r : Nat} (table : BusinessIndex.Table g point a r)
    (slot : Option (Fin r)) : List (BusinessIndex.Entry g point) :=
  (slot.map table.ready.get).getD []

/-- The ready signal has already been resolved by this handle. No directory
lookup and no examination of a batch outside the two native buckets. -/
def pick {a r : Nat} (table : BusinessIndex.Table g point a r)
    (physical : Fin a) (ready : Option (Fin r)) : List (BusinessIndex.Entry g point) :=
  (table.physical.get physical).merge (atReady table ready) (fun x y => decide (x.2≤y.2))

omit [DecidableEq A] [DecidableEq T] in
theorem pick_same {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (dispatch : Dispatch ports rows a r) (handle : A) (key : ℝ) (serial : Nat) :
    let c := ClosedPhysicalRoot.event ports handle key serial
    pick dispatch.table (dispatch.physical handle) (dispatch.ready handle) =
      BusinessIndex.select dispatch.table dispatch.numbering c := by
  let c := ClosedPhysicalRoot.event ports handle key serial
  have address : c.address = (dispatch.physical handle).val := dispatch.physical_agrees handle
  have valid : c.address<a := address ▸ (dispatch.physical handle).isLt
  have ready : dispatch.ready handle = (BusinessIndex.fireSignal c).bind dispatch.numbering.number :=
    dispatch.ready_agrees handle
  have samePhysical : BusinessIndex.physicalAt dispatch.table c = dispatch.table.physical.get (dispatch.physical handle) := by
    simp only [BusinessIndex.physicalAt,valid,dite_true]
    exact congrArg dispatch.table.physical.get (Fin.ext address)
  have sameReady : BusinessIndex.readyAt dispatch.table dispatch.numbering c = atReady dispatch.table (dispatch.ready handle) := by
    rw [ready]
    unfold BusinessIndex.readyAt atReady
    cases (BusinessIndex.fireSignal c).bind dispatch.numbering.number <;> rfl
  change pick dispatch.table (dispatch.physical handle) (dispatch.ready handle) =
    BusinessIndex.select dispatch.table dispatch.numbering c
  unfold pick BusinessIndex.select
  rw [samePhysical,sameReady]
  rfl

private def deliver {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (dispatch : Dispatch ports rows a r) (handle : A) (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) :
    BusinessIndex.Accumulator T :=
  (pick dispatch.table (dispatch.physical handle) (dispatch.ready handle)).foldl
    (fun acc w => PhysicalBusiness.send c snapshot front acc w.1) (snapshot,[])

omit [DecidableEq A] in
theorem deliver_same {a r : Nat} {ports : Ports A T} {rows : GraphRows g point}
    (dispatch : Dispatch ports rows a r) (handle : A) (key : ℝ) (serial : Nat)
    (snapshot : Body T) (front : Fire → Cut ℝ) :
    let c := ClosedPhysicalRoot.event ports handle key serial
    deliver dispatch handle c snapshot front = rows.deliver c front snapshot := by
  let c := ClosedPhysicalRoot.event ports handle key serial
  have valid : c.address<a := (dispatch.physical_agrees handle) ▸ (dispatch.physical handle).isLt
  have picked := pick_same dispatch handle key serial
  unfold deliver
  rw [picked]
  change BusinessIndex.deliver dispatch.table dispatch.numbering c snapshot front = _
  rw [dispatch.registered]
  exact BusinessIndex.deliver_same dispatch.numbering rows dispatch.coverage c valid snapshot front

/-- The same closed-root transaction with pre-numbered writer buckets. -/
def work {a r : Nat} {ports : Ports A T} {rows : GraphRows g point} (dispatch : Dispatch ports rows a r)
    (cuts : A → Cut ℝ) (site : A) (key : ℝ) (book : Book A T) : Book A T × List (WindowExhaustion.Offer A) :=
  let c := ClosedPhysicalRoot.event ports site key book.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate ports cuts) c book.physical
  let result := deliver dispatch site c snapshot (fun y => cuts (ports.destination y))
  let log := result.2.map (ScalarExecution.Proposal.written c)
  let localRows := result.2.filter (fun q => q.target.root == ports.root)
  (⟨result.1,book.next+1,(site,c)::book.events,log++book.offers,(c,snapshot)::book.samples⟩,
   localRows.map (fun q => ⟨ports.destination q.target,q.scalar,q.frontier.endpoint⟩))

omit [DecidableEq A] in
theorem work_same {a r : Nat} {ports : Ports A T} {rows : GraphRows g point} (dispatch : Dispatch ports rows a r)
    (cuts : A → Cut ℝ) (site : A) (key : ℝ) (book : Book A T) :
    work dispatch cuts site key book = ClosedPhysicalRoot.work ports rows cuts site key book := by
  simp only [work,ClosedPhysicalRoot.work,deliver_same dispatch site key book.next]

/-- Archive the same inherited native cut and actual passive snapshot as the
reference leaf. Only the writer dispatch changes. -/
def act {a r : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ)
    (fire : Fire) (state : State A T tree) : State A T tree :=
  let result := work dispatch (cutsFor loc cuts) handle fire.key state.book
  let sample := result.1.samples.head (by simp [result,work])
  let reading : Reading tree := ⟨sample.1,leaf,cuts⟩
  let next := {state.machine with body := result.1, finished := fun a => a == handle || state.machine.finished a}
  ⟨result.2.foldl WindowExhaustion.update next,⟨handle,reading,state.book.physical,sample.2⟩ :: state.samples⟩

theorem act_same {a r : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ)
    (fire : Fire) (state : State A T tree) :
    act loc dispatch leaf handle cuts fire state = NativePhysicalCalendar.act loc rows leaf handle cuts fire state := by
  simp only [act,NativePhysicalCalendar.act,work_same]

def leafAction {a r : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) :
    NativeSchedule.Action (State A T tree) where
  pending := fun s =>
    if s.machine.finished handle then none
    else some (ClosedPhysicalRoot.event loc.ports handle (s.machine.key handle) s.book.next)
  business := act loc dispatch leaf handle cuts

theorem leaf_action_same {a r : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) :
    leafAction loc dispatch leaf handle cuts = NativePhysicalCalendar.leafAction loc rows leaf handle cuts := by
  have business : act loc dispatch leaf handle cuts = NativePhysicalCalendar.act loc rows leaf handle cuts := by
    funext f s
    exact act_same loc dispatch leaf handle cuts f s
  simp only [leafAction,NativePhysicalCalendar.leafAction,business]

/-- Supply the one prepared table to every real leaf of the native plan.
Choices, skipped sites, and all native cuts remain the original ones. -/
def decorate {a r : Nat} {full : MarkTree.Tree ℝ} (loc : Addressing A T full) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) :
    {tree : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} → Plan (State A T full) tree lo hi →
      (Site tree → Site full) → ((Site tree → Cut ℝ) → Site full → Cut ℝ) → Plan (State A T full) tree lo hi
  | _, _, _, .skip given, _, _ => .skip given
  | _, _, _, .choose given current, embed, lift => .choose given fun s => decorate loc dispatch (current s) embed lift
  | _, _, hi, .leaf mark given _, embed, lift =>
    let leaf := embed (.vertex mark)
    match loc.handle leaf with
    | none => .skip given
    | some handle => .leaf mark given (leafAction loc dispatch leaf handle (lift (fun _ => hi)))
  | _, _, _, .cell cell left right, embed, lift =>
    .cell cell
      (decorate loc dispatch left (embed ∘ Site.left) (fun cuts => lift (PhysicalBusiness.leftView cell cuts)))
      (decorate loc dispatch right (embed ∘ Site.right) (fun cuts => lift (PhysicalBusiness.rightView cell cuts)))
  | _, _, _, .within before inner after, embed, lift => .within before (decorate loc dispatch inner embed lift) after
  | _, _, _, .next first between later, embed, lift =>
    .next (decorate loc dispatch first embed lift) between (decorate loc dispatch later embed lift)

theorem decorated_same {a r : Nat} {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) {lo : ℝ} {hi : Cut ℝ} (plan : Plan (State A T full) tree lo hi)
    (embed : Site tree → Site full) (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ) :
    decorate loc dispatch plan embed lift = NativePhysicalCalendar.decorate loc rows plan embed lift := by
  induction plan with
  | skip => rfl
  | choose given current ih =>
    have step : (fun s => decorate loc dispatch (current s) embed lift) =
        (fun s => NativePhysicalCalendar.decorate loc rows (current s) embed lift) :=
      funext (fun s => ih s embed lift)
    simp only [decorate,NativePhysicalCalendar.decorate,step]
  | @leaf mark lo hi given prior =>
    cases key : loc.handle (embed (.vertex mark)) <;>
      simp only [decorate,NativePhysicalCalendar.decorate,key,leaf_action_same]
  | cell _ _ _ first second =>
    simp only [decorate,NativePhysicalCalendar.decorate,first,second]
  | within _ _ _ ih =>
    simp only [decorate,NativePhysicalCalendar.decorate,ih]
  | next _ _ _ first second =>
    simp only [decorate,NativePhysicalCalendar.decorate,first,second]

def run {a r : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) (layout : Layout (State A T tree) tree)
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (state : State A T tree) :
    State A T tree × List (Reading tree) :=
  let plan := NativeSchedule.compile layout lo hi bounds
  NativeSchedule.run (decorate loc dispatch plan id id) state.book.next state

theorem run_same {a r : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows a r) (layout : Layout (State A T tree) tree)
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (state : State A T tree) :
    run loc dispatch layout lo hi bounds state = NativePhysicalCalendar.run loc rows layout lo hi bounds state := by
  simp only [run,NativePhysicalCalendar.run,decorated_same,NativePhysicalCalendar.compile]

/-- The finite native layout compiles its tables once per run. -/
def runFinite {size a : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing (Fin size) T tree)
    (rows : GraphRows g point) (bounded : ∀ h, (loc.ports.template h).address<a)
    (layout : Layout (State (Fin size) T tree) tree) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (lowerCut lo).Included hi) (state : State (Fin size) T tree) :
    State (Fin size) T tree × List (Reading tree) :=
  run loc (prepareFinite loc.ports rows bounded) layout lo hi bounds state

theorem finite_run_same {size a : Nat} {tree : MarkTree.Tree ℝ} (loc : Addressing (Fin size) T tree)
    (rows : GraphRows g point) (bounded : ∀ h, (loc.ports.template h).address<a)
    (layout : Layout (State (Fin size) T tree) tree) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (lowerCut lo).Included hi) (state : State (Fin size) T tree) :
    runFinite loc rows bounded layout lo hi bounds state = NativePhysicalCalendar.run loc rows layout lo hi bounds state :=
  run_same loc (prepareFinite loc.ports rows bounded) layout lo hi bounds state

/-- The actual original-ID native root uses the same finite addresses as the
writer table. Its prepared index persists for the whole native run. -/
def runOriginal {n m : Nat} (input : NativeRootLayout.Input n m) :=
  runFinite input.addressing input.rows (a := n) (fun h => h.isLt)
    input.layout 0 input.upperCut input.bounds input.start

theorem original_run_same {n m : Nat} (input : NativeRootLayout.Input n m) :
    runOriginal input = input.run :=
  finite_run_same input.addressing input.rows (a := n) (fun h => h.isLt)
    input.layout 0 input.upperCut input.bounds input.start

end UndirectedSSSP.IndexedNativeCalendar
