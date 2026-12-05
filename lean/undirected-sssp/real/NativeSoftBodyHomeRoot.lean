import NativeSoftBodyHomeDriver
import NativeSoftBodyMeasuredRun

/-! Execute the full capped kernel with original-home routing. Both the
per-body donor pools and the current-root guard refer to the same physical
frame, store, and header page. -/

noncomputable section
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeSoftBodyHomeRoot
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
open NativeSoftBodyGrowingBodies (width)
variable (roster : List T) (subset : ∀x t,t∈(order x).entries.toList → t∈roster)
variable (cur : Fin r) (date : cur.val=loc.ports.root)
variable (tab : Vector (List (NativeSoftBodyHomeCalendar.Event n)) b)
variable (compiled : tab=NativeSoftBodyHomeDirectory.rows owner home cur (NativeSoftBodyHomeDirectory.table addr home r roster))
local notation "ctx" => NativeSoftBodyHomePool.context addr owner home degree roster loc.ports.root (width plans)

include ordered widths empty assigned narrow mono rooted subset date compiled in
def driver (registered : Prepared (h:=h) plans loc) (owners : Array Nat) :
    NativeSoftBodyKernelSelector.Driver slots loc family (ctx) view := by
  intro c x a z cuts cutAt priced s whereAt atSite headers
  let fallback := NativeSoftBodyHomeDriver.plain addr owner home degree roster slots loc plans (w x) (order x) (pages x)
    (empty x) (widths x) (ordered x) (narrow x) mono (subset x) rooted cur date tab compiled x a z cuts cutAt priced s
    (body x) (assigned x)
  cases chosen : body x with
  | none => exact fallback
  | some j =>
    let spec_ := plans.get j
    cases wired : NativeSoftBodyGrowingDirectory.select plans loc slots registered.page j a with
    | none => exact fallback
    | some e =>
      let at_ := NativeSoftBodyGrowingRegistration.occurrence spec_.view spec_.spine loc a e c whereAt
      have scoped : Scope addr owner (order x) (some j) := by simpa only [chosen] using assigned x
      exact NativeSoftBodyHomeDriver.native addr owner home degree roster slots loc plans (w x) (order x) (pages x)
        (empty x) (widths x) (ordered x) (narrow x) mono (subset x) rooted cur date tab compiled x a z cuts cutAt priced s
        compare src.index owners headers j at_ (registered.routes.get (slots.position a)) scoped

variable (packets : Array (Option (NativeColdBuild.Packet G pts))) (program : NativeColdBuild.Prepared G pts h full)
variable (verified : NativeSoftBodyFusedProgram.Matches packets (NativeClockBlueprint.size full) program.depth program.program view 0 0)

include ordered widths empty assigned narrow mono rooted subset date compiled in
def action (registered : Prepared (h:=h) plans loc) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :=
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let leaf : NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full) (ctx) := by
    intro bit tag node win id parent pos fit space within state page
    exact NativeSoftBodyKernelSelector.select slots loc family (ctx) view src ordinal ranked inverse words rfl
      (driver addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
        src view compare plans roster subset cur date tab compiled registered words) win pos fit space within state page
  NativeSoftBodyMeasuredWarm.run slots program.leaders (visitor slots loc family) view (NativeClockBlueprint.size full) packets (@leaf)
    program.depth program.program ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view _) verified
    (fun _ seen => ⟨_,_,seen⟩) (fresh program.depth program.program lo) s

include ordered widths empty assigned narrow mono rooted subset date compiled in
def run (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b) :=
  let page := NativeSoftBodyGrowingDirectory.prepare plans loc body slots
  let op := action addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
    src ordinal ranked view inverse compare plans roster subset cur date tab compiled packets program verified page lo hi s
  let initial : NativeSoftBodyHomePool.State n (width plans) := ⟨NativeSoftBodyGrowingBodies.start loc plans page carry,0,0⟩
  op.eval (⟨initial,NativeSoftBodyWarmProgram.blank (NativeClockBlueprint.size full)⟩,0)

include ordered widths empty assigned narrow mono rooted subset date compiled in
theorem actual (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b)
    (ok : Valid addr owner home degree s.store.machine.body carry)
    (past : NativeSoftBodyHomeCoverage.Past addr owner home roster (loc.ports.root+1) carry)
    (quiet : NativeSoftBodyParkedGuard.Parked carry) :
    let out := run addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
      src ordinal ranked view inverse compare plans roster subset cur date tab compiled packets program verified lo hi s carry
    let ref := NativeCappedKernel.run slots program.leaders (visitor slots loc family) program.depth program.program
      ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view (NativeClockBlueprint.size full)).pos.native
      (fresh program.depth program.program lo) s
    out.1=ref ∧ NativeSoftBodyHomePool.Good addr owner home degree roster loc.ports.root (issued ref).2 out.2.1.base ∧
      NativeSoftBodyWarmProgram.Good out.2.1.page ∧ NativeSoftBodyWarmProgram.Logged out.2.1.page := by
  let page := NativeSoftBodyGrowingDirectory.prepare plans loc body slots
  let op := action addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
    src ordinal ranked view inverse compare plans roster subset cur date tab compiled packets program verified page lo hi s
  let initial : NativeSoftBodyHomePool.State n (width plans) := ⟨NativeSoftBodyGrowingBodies.start loc plans page carry,0,0⟩
  let warm := NativeSoftBodyWarmProgram.blank (NativeClockBlueprint.size full)
  have seed := NativeSoftBodyGrowingBodies.started addr owner home degree loc plans page s.store.machine.body carry ok
  exact op.correct (⟨initial,warm⟩,0)
    (show NativeSoftBodyHomePool.Good addr owner home degree roster loc.ports.root s.store.machine.body initial ∧
       NativeSoftBodyWarmProgram.Good warm ∧ NativeSoftBodyWarmProgram.Logged warm from
       ⟨⟨seed,past,quiet,rfl⟩,⟨le_rfl,le_rfl⟩,⟨[],.init⟩⟩) trivial

include ordered widths empty assigned narrow mono rooted subset date compiled in
theorem counted (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b)
    (ok : Valid addr owner home degree s.store.machine.body carry)
    (past : NativeSoftBodyHomeCoverage.Past addr owner home roster (loc.ports.root+1) carry)
    (quiet : NativeSoftBodyParkedGuard.Parked carry) :
    let out := run addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
      src ordinal ranked view inverse compare plans roster subset cur date tab compiled packets program verified lo hi s carry
    out.2.2=NativeObservedRecursiveProbes.failed slots program.leaders loc family program.depth program.program
      ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view (NativeClockBlueprint.size full)).pos.native
      (fresh program.depth program.program lo) s := by
  let page := NativeSoftBodyGrowingDirectory.prepare plans loc body slots
  let initial : NativeSoftBodyHomePool.State n (width plans) := ⟨NativeSoftBodyGrowingBodies.start loc plans page carry,0,0⟩
  let warm := NativeSoftBodyWarmProgram.blank (NativeClockBlueprint.size full)
  have seed := NativeSoftBodyGrowingBodies.started addr owner home degree loc plans page s.store.machine.body carry ok
  have ready : NativeSoftBodyHomePool.Good addr owner home degree roster loc.ports.root s.store.machine.body initial ∧
      NativeSoftBodyWarmProgram.Good warm ∧ NativeSoftBodyWarmProgram.Logged warm :=
    ⟨⟨seed,past,quiet,rfl⟩,⟨le_rfl,le_rfl⟩,⟨[],.init⟩⟩
  unfold run action
  exact (NativeSoftBodyMeasuredRun.counted (ctx:=ctx) slots program.leaders loc family view (NativeClockBlueprint.size full)
    packets _ program.depth program.program _ _ verified _ _ s ⟨initial,warm⟩ 0 ready trivial).trans (Nat.zero_add _)

end UndirectedSSSP.NativeSoftBodyHomeRoot
