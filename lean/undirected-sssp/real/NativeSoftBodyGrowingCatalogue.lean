import NativeSoftBodyGrowingBodies
import NativeSoftBodyGrowingSupport

/-! The grouped root selects its body templates from the actual source rows.
Both named callback handles and passive role sites are derived from the
given physical mount, including tickets that have no emitting handle. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeSoftBodyGrowingCatalogue
open scoped NNReal
open NativeSoftBodyFrontierTransaction (Carry Valid Scope)
open NativeSoftBodyCarryLeaf (visitor)
open NativeCappedAuxSweep (issued)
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



variable (compare : DecidableLE ℝ) (source : GraphRows G point)
variable (table : Array (Option (NativeColdBuild.Packet G pts))) (code : NativeColdBuild.Prepared G pts h full)
variable (verified : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size full) code.depth code.program view 0 0)

include ordered widths empty assigned narrow mono rooted in
def run (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b) :=
  let templates := NativeSoftBodyGrowingSupport.templates loc addr owner body slots source.tickets
  NativeSoftBodyGrowingBodies.run addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono
    rooted w src ordinal ranked view inverse compare templates table code verified lo hi s carry

include ordered widths empty assigned narrow mono rooted in
theorem actual (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) (carry : Carry n b)
    (old : Valid addr owner home degree s.store.machine.body carry) :
    let result := run addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono
      rooted w src ordinal ranked view inverse compare source table code verified lo hi s carry
    let reference := NativeCappedKernel.run slots code.leaders (visitor slots loc family) code.depth code.program
      ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view (NativeClockBlueprint.size full)).pos.native
      (fresh code.depth code.program lo) s
    result.1=reference ∧ NativeSoftBodyGrowingPool.Ready addr owner home degree (issued reference).2 result.2.base ∧
      NativeSoftBodyWarmProgram.Good result.2.page ∧ NativeSoftBodyWarmProgram.Logged result.2.page :=
  NativeSoftBodyGrowingBodies.actual addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono
    rooted w src ordinal ranked view inverse compare
    (NativeSoftBodyGrowingSupport.templates loc addr owner body slots source.tickets) table code verified lo hi s carry old

end UndirectedSSSP.NativeSoftBodyGrowingCatalogue
