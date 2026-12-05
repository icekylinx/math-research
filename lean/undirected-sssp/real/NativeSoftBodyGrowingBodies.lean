import NativeSoftBodyGrowingDirectory

/-! Execute all registered soft bodies together inside a single capped root.
The current physical site chooses one body slot. Fused clock descent, page
writes, exterior actions, and the passive raw store all remain shared. -/

noncomputable section
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeSoftBodyGrowingBodies
open scoped NNReal
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyGrowingDirectory (Template Plan Prepared)
open NativeSoftBodyGrowingPool (Rows Pool Ready)
open NativeSoftBodyFrontierTransaction (Carry Valid Scope)
open NativeSoftBodyCarryLeaf (visitor)
open NativeCappedAuxSweep (issued log)
open NativeColdOffers (Handles)
open NativeColdProgram (fresh)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open IndexedPassiveRetirement (TicketOrder)
open NativeColdPhysical (State)
open OriginalOutput (Graph)
open MarkTree (Site)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable {full : MarkTree.Tree ℝ}
variable (addr : IndexedPassiveRetirement.Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat)

variable (slots : Handles A h) (loc : Addressing A T full)
variable (family : Site full→GraphRows G point) (body : Site full→Option (Fin b))
variable (order : Site full→TicketOrder T) (ordered : ∀x,(order x).entries.toList=(family x).tickets)
variable (widths : ∀x t,degree t=((family x).internal t).length)
variable (pages : (x : Site full) → NativeSoftBodyReadyHeap.Heap (order x))
variable (empty : ∀x,NativeSoftBodyHeapClosure.Empty (order x) (pages x))
variable (assigned : ∀x,Scope addr owner (order x) (body x))
variable (narrow : ∀x t,((order x).positions t).length≤1) (mono : ∀t,Monotone (loc.ports.adjust t))
variable (rooted : ∀t,home (addr.slot t)≤loc.ports.ticketRoot t)
variable (w : (x : Site full)→IndexedNativeCalendar.Dispatch loc.ports (family x) rc rr)


variable (src : NativeSoftBodyActiveFrames.Source full) (ordinal : A→Nat) (ranked : ∀a,ordinal a=OrderedCuts.rank (loc.address a))
variable (view : NativeColdGeometry.View A none full)
variable (inverse : ∀x a,loc.handle x=some a → loc.address a=x)


variable (compare : DecidableLE ℝ) (plans : Vector (Plan n full) b)
def width (j : Fin b) := (plans.get j).spine.width

variable (registered : Prepared (h:=h) plans loc)

def initialRow (j : Fin b) (carry : Carry n b) : Resident n (width plans j) b :=
  let t := plans.get j
  let bank := NativeSoftBodyGrowingAt.start t.view.tree t.tickets.get t.base t.spine.width carry
  ⟨⟨bank,HandledHeap.blank t.spine.width ℝ,0⟩,WarmCursor.prepare t.spine.width (registered.rosters.get j),[],0,0,0,0⟩

def start (carry : Carry n b) : Pool n (width plans) :=
  ⟨Rows.ofFn (width plans) (fun j => initialRow loc plans registered j carry),carry,0,0⟩

theorem started (book : ClosedPhysicalRoot.Book A T) (carry : Carry n b)
    (ok : Valid addr owner home degree book carry) :
    Ready addr owner home degree book (start loc plans registered carry) := by
  refine ⟨ok,?_,?_⟩
  · intro j
    change NativeSoftBodyGrowingLocals.Locals (((Rows.ofFn (width plans) _).get j).state.bank)
    rw [NativeSoftBodyGrowingPool.booted]
    let t := plans.get j
    exact (NativeSoftBodyGrowingAt.started t.view.tree t.tickets.get t.base t.spine.width carry).1
  · intro j
    change NativeSoftBodyGrowingInput.Held (((Rows.ofFn (width plans) _).get j).state.bank)
    rw [NativeSoftBodyGrowingPool.booted]
    let t := plans.get j
    exact NativeSoftBodyGrowingInput.initialHeld t.view.tree t.tickets.get t.base t.spine.width carry

include ordered widths empty assigned narrow mono rooted in
def select (directory : Array Nat) (prepared : directory=NativeCappedFrameOwners.build view (NativeCutPatches.index full)) :
    NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full)
      (NativeSoftBodyGrowingPool.context addr owner home degree (width plans)) := by
  intro bit tag leaf win id parent pos fit space within s headers
  let x := pos.pos.native.embed (.vertex bit)
  cases chosen : body x with
  | none =>
    let ordinary := NativeSoftBodyCarryLeaf.fusedLeaf addr owner home degree slots loc family body order ordered widths
      pages empty assigned narrow mono rooted w src ordinal ranked view inverse directory prepared
    exact NativeSoftBodyGrowingPool.passive addr owner home degree (ordinary win pos fit space within s)
  | some j =>
    let t := plans.get j
    let read := NativeSoftBodyGrowingDirectory.select plans loc slots registered.page j
    let op := NativeSoftBodyGrowingRoot.selectWith t.view t.spine addr owner home degree slots loc family body order ordered widths
      pages empty assigned narrow mono rooted w src ordinal ranked view inverse directory prepared compare t.directory j read
    exact NativeSoftBodyGrowingPool.focus addr owner home degree j (op win pos fit space within s headers)

variable (templates : Vector (Template n full) b) (table : Array (Option (NativeColdBuild.Packet G pts)))
variable (code : NativeColdBuild.Prepared G pts h full)
variable (verified : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size full) code.depth code.program view 0 0)

include ordered widths empty assigned narrow mono rooted in
def execute (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b) :=
  let page := NativeSoftBodyGrowingDirectory.prepare plans loc body slots
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let leaf : NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full)
      (NativeSoftBodyGrowingPool.context addr owner home degree (width plans)) := by
    intro bit tag node win id parent pos fit space within s headers
    exact select addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono
      rooted w src ordinal ranked view inverse compare plans page words rfl win pos fit space within s headers
  let op := NativeSoftBodyWarmProgram.run slots code.leaders (visitor slots loc family) view (NativeClockBlueprint.size full)
    table (@leaf) code.depth code.program ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view _) verified
    (fun _ seen => ⟨_,_,seen⟩) (fresh code.depth code.program lo) s
  op.eval ⟨start loc plans page carry,NativeSoftBodyWarmProgram.blank (NativeClockBlueprint.size full)⟩

include ordered widths empty assigned narrow mono rooted in
theorem executed (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b)
    (old : Valid addr owner home degree s.store.machine.body carry) :
    let result := execute addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
      src ordinal ranked view inverse compare plans table code verified lo hi s carry
    let reference := NativeCappedKernel.run slots code.leaders (visitor slots loc family) code.depth code.program
      ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view (NativeClockBlueprint.size full)).pos.native
      (fresh code.depth code.program lo) s
    result.1=reference ∧ Ready addr owner home degree (issued reference).2 result.2.base ∧
      NativeSoftBodyWarmProgram.Good result.2.page ∧ NativeSoftBodyWarmProgram.Logged result.2.page := by
  let page := NativeSoftBodyGrowingDirectory.prepare plans loc body slots
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let leaf : NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full)
      (NativeSoftBodyGrowingPool.context addr owner home degree (width plans)) := by
    intro bit tag node win id parent pos fit space within s headers
    exact select addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono
      rooted w src ordinal ranked view inverse compare plans page words rfl win pos fit space within s headers
  let op := NativeSoftBodyWarmProgram.run slots code.leaders (visitor slots loc family) view (NativeClockBlueprint.size full)
    table (@leaf) code.depth code.program ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view _) verified
    (fun _ seen => ⟨_,_,seen⟩) (fresh code.depth code.program lo) s
  let initial := start loc plans page carry
  let warm := NativeSoftBodyWarmProgram.blank (NativeClockBlueprint.size full)
  have seed := started addr owner home degree loc plans page s.store.machine.body carry old
  exact op.correct ⟨initial,warm⟩
    (show _ ∧ NativeSoftBodyWarmProgram.Good warm ∧ NativeSoftBodyWarmProgram.Logged warm from
      ⟨seed,⟨le_rfl,le_rfl⟩,⟨[],.init⟩⟩) trivial

include ordered widths empty assigned narrow mono rooted in
def run (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b) :=
  execute addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
    src ordinal ranked view inverse compare (templates.map NativeSoftBodyGrowingDirectory.compile) table code verified lo hi s carry

include ordered widths empty assigned narrow mono rooted in
theorem actual (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b)
    (old : Valid addr owner home degree s.store.machine.body carry) :
    let result := run addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
      src ordinal ranked view inverse compare templates table code verified lo hi s carry
    let reference := NativeCappedKernel.run slots code.leaders (visitor slots loc family) code.depth code.program
      ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view (NativeClockBlueprint.size full)).pos.native
      (fresh code.depth code.program lo) s
    result.1=reference ∧ Ready addr owner home degree (issued reference).2 result.2.base ∧
      NativeSoftBodyWarmProgram.Good result.2.page ∧ NativeSoftBodyWarmProgram.Logged result.2.page :=
  executed addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
    src ordinal ranked view inverse compare (templates.map NativeSoftBodyGrowingDirectory.compile) table code verified lo hi s carry old

end UndirectedSSSP.NativeSoftBodyGrowingBodies
