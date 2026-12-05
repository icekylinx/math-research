import NativeSoftBodyGrowingBoot

/-! Build a physical root's pruned spine directory once, start its registered
cursor from those stored wires, execute the real capped kernel, and expire
the remaining sessions against the final page returned by that execution. -/

noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeSoftBodyGrowingExecution
open scoped NNReal
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyFrontierTransaction (Carry Valid Scope)
open NativeSoftBodyCarryLeaf (visitor)
open NativeCappedAuxSweep (issued log)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Window fresh)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open IndexedPassiveRetirement (TicketOrder)
open NativeColdPhysical (State)
open OriginalOutput (Graph)
open MarkTree (Site)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable {full : MarkTree.Tree ℝ} (v : NativeVirtualTree.View full) (p : NativeWarmPaths.Spine v.tree)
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

variable (compare : DecidableLE ℝ) (tickets : Vector (Site v.tree) n) (base : Nat) (focus : Fin b)
variable (table : Array (Option (NativeColdBuild.Packet G pts))) (code : NativeColdBuild.Prepared G pts h full)
variable (verified : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size full) code.depth code.program view 0 0)

include ordered widths empty assigned narrow mono rooted in
def run (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b) :=
  let wires := NativeSoftBodyGrowingRegistration.build v p loc slots
  let dir := NativeSoftBodyFusedRoster.prepare v p tickets base
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let initial := NativeSoftBodyGrowingBoot.start v p loc body focus wires tickets base carry
  let op := NativeSoftBodyGrowingRoot.root v p addr owner home degree slots loc family body order ordered widths
    pages empty assigned narrow mono rooted w src ordinal ranked view inverse compare dir focus wires table code verified lo hi s
  let got := op.eval ⟨initial,NativeSoftBodyWarmProgram.blank (NativeClockBlueprint.size full)⟩
  (got.1,NativeSoftBodyGrowingBoot.finish words got.2.page dir got.2.base,got.2.page)

include ordered widths empty assigned narrow mono rooted in
theorem actual (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b)
    (old : Valid addr owner home degree s.store.machine.body carry) :
    let result := run v p addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono
      rooted w src ordinal ranked view inverse compare tickets base focus table code verified lo hi s carry
    let reference := NativeCappedKernel.run slots code.leaders (visitor slots loc family) code.depth code.program
      ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view (NativeClockBlueprint.size full)).pos.native
      (fresh code.depth code.program lo) s
    result.1=reference ∧ NativeSoftBodyGrowingService.Good addr owner home degree (issued reference).2 result.2.1.state.bank ∧
      (∀i,result.2.1.state.bank.active.get i=none) ∧ NativeSoftBodyWarmProgram.Logged result.2.2 := by
  let wires := NativeSoftBodyGrowingRegistration.build v p loc slots
  let dir := NativeSoftBodyFusedRoster.prepare v p tickets base
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let initial := NativeSoftBodyGrowingBoot.start v p loc body focus wires tickets base carry
  let op := NativeSoftBodyGrowingRoot.root v p addr owner home degree slots loc family body order ordered widths
    pages empty assigned narrow mono rooted w src ordinal ranked view inverse compare dir focus wires table code verified lo hi s
  let room := NativeClockBlueprint.size full
  let warm := NativeSoftBodyWarmProgram.blank room
  let got := op.eval ⟨initial,warm⟩
  have boot := NativeSoftBodyGrowingBoot.initialized v p loc body focus addr owner home degree wires tickets base s.store.machine.body carry old
  obtain ⟨same,good⟩ := op.correct ⟨initial,warm⟩
    (show _ ∧ NativeSoftBodyWarmProgram.Good warm ∧ NativeSoftBodyWarmProgram.Logged warm from
      ⟨boot,⟨le_rfl,le_rfl⟩,⟨[],.init⟩⟩) trivial
  have closed := NativeSoftBodyGrowingBoot.finished addr owner home degree words got.2.page dir got.2.base
    _ good.1 good.2.1 good.2.2
  exact ⟨same,closed.1,closed.2.1,good.2.2⟩

end UndirectedSSSP.NativeSoftBodyGrowingExecution
