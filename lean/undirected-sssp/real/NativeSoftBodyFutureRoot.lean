import NativeSoftBodyCarryGrid
import NativeSoftBodyCallbackBase

/-! The measured future-generation revisits of the actual root are paid
once by its resident owner handles. Group refreshes and resumed frames
carry this same potential through every intervening callback. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeSoftBodyFutureRoot
open NativeSoftBodyCarryLeaf (context visitor fusedRoot fusedLeaf)
open NativeSoftBodyObservedGrid (Seen)
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyHeaderFields (Agrees)
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyFrontierTransaction (Carry Valid transact Scope)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Window fresh)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open IndexedPassiveRetirement (TicketOrder)
open OriginalOutput (Graph)
open MarkTree (Site)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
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
include ordered widths empty assigned narrow mono rooted in
theorem charged (table : Array (Option (NativeColdBuild.Packet G pts))) (code : NativeColdBuild.Prepared G pts h full)
    (verified : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size full) code.depth code.program view 0 0)
    (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h)
    (carry : Carry n b) (ready : Valid addr owner home degree s.store.machine.body carry) :
    let op := fusedRoot addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
      src ordinal ranked view inverse table code verified lo hi s
    let out := op.eval carry
    NativeSoftBodyFrontierTransaction.futureMass owner loc.ports.root out.2≤
      NativeSoftBodyFrontierTransaction.futureMass owner loc.ports.root carry ∧
      out.2.futureRevisits≤carry.futureRevisits+n := by
  let room := NativeClockBlueprint.size full
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let vis := visitor slots loc family
  let selected : NativeSoftBodyFusedTraversal.Leaf (h:=h) vis view room (context addr owner home degree) :=
    fusedLeaf addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w src ordinal ranked view inverse words rfl
  let leaf : NativeSoftBodyWarmProgram.Select vis view room (context addr owner home degree) :=
    fun {bit tag leaf} win {id parent} c fit space heard live _page => @selected bit tag leaf win id parent c fit space heard live
  let execute := NativeSoftBodyWarmRootGrid.execute slots code.leaders loc family view table code.program lo hi s verified leaf
  let base : NativeSoftBodyWarmProgram.Resident (Carry n b) room := ⟨carry,NativeSoftBodyWarmProgram.blank room⟩
  have valid : (NativeSoftBodyWarmProgram.context (context addr owner home degree) room).ready (log s) base :=
    ⟨ready,⟨le_rfl,le_rfl⟩,⟨[],.init⟩⟩
  let bound := NativeSoftBodyFrontierTransaction.futureMass owner loc.ports.root carry
  let P (c : Carry n b) := NativeSoftBodyFrontierTransaction.futureMass owner loc.ports.root c≤bound
  have safe : NativeSoftBodyCallbackBase.SafeLeaves vis view room P leaf := by
    intro bit tag v win id parent c fit space within s _page
    exact (NativeSoftBodyCarryLeaf.countedLeaf addr owner home degree slots loc family body order ordered widths pages empty assigned
      narrow mono rooted w src ordinal ranked view inverse words rfl win c fit space within s).property bound
  have debit : P (execute.eval base).2.base := by
    exact (NativeSoftBodyCallbackBase.guarded slots code.leaders vis view room table leaf P safe
      code.depth code.program ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view _) verified
      (fun _ seen => ⟨_,_,seen⟩) (fresh code.depth code.program lo) s) base valid trivial le_rfl
  refine ⟨debit,?_⟩
  change (execute.eval base).2.base.futureRevisits≤carry.futureRevisits+n
  change (execute.eval base).2.base.futureRevisits+_≤carry.futureRevisits+_ at debit
  have cap := NativeSoftBodySplitMass.limit owner loc.ports.root carry.waiting
  omega

end UndirectedSSSP.NativeSoftBodyFutureRoot
