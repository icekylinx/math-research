import NativeOrdinaryTimelyCalls
import NativeOrdinaryResumeExhaustion
import NativeOrdinaryIngressFrontier
import NativeOrdinaryWireRegistration
import NativeOrdinaryLiteralReceipts
import NativeCappedMemoryDeadlines

/-! A real resumed call enforces scalar receipt deadlines at its actual clipped frontier. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryReceiptBarrier
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows horizon)
open NativeOrdinaryService (Receipt Seed)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option maxHeartbeats 1300000
set_option pp.maxSteps 3000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "Child" => Fin (r.2.tail.length+1)
variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => NativeBranchAtomPrograms.site P child ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "wires" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "graph" => OriginalSSSP.Graph local_
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "all_" => NativeClippedDiscovery.complete local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "slot" => NativeOrdinaryAddresses.slots tree all_
local notation "size" => NativeOrdinaryAddresses.h K
local notation "addr" => NativeOrdinaryAddresses.address tree all_
local notation "source_" => NativeSubatomBusinessRows.handle local_ conn src 0 (LocalCopies.native src .inward)
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "names" => some ∘ (tree).name mark
local notation "ports" => NativeOrdinaryWriters.ports root 0 source_
local notation "loc" => (⟨ports,names,addr⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 source_
local notation "directory" => NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 source_
local notation "visitor" => NativeCappedIndexedJob.visitor slot loc writer
local notation "code" => NativeOrdinaryService.compile local_ conn src 0 4 (by decide) q pos span
local notation "Rec" => Receipt G P.source point
local notation "S" => NativeColdPhysical.State (Fin K) (Fin K) clock size
local notation "Session" => NativeOrdinaryService.Session local_ conn src 0 4 (by decide) q pos span
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "begin_" => NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q pos span
local notation "step_" => NativeOrdinaryService.step local_ conn src 0 4 (by decide) q pos span
local notation "ready" => NativeOrdinaryService.Ready local_ conn src 0 4 (by decide) q pos span

local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock

local notation "shape" => Classical.choice (NativeOrdinaryService.shape local_ conn src 0 4 (by decide) q pos span)
local notation "ticks" => NativeBranchPayments.count (NativeBranchCalendarGeometry.ofInput P) (horizon P r)
local notation "parent" => fun j => NativeClockMachine.Parent.localCell (frame j)
local notation "business" => NativeOrdinaryWriters.writers graph (pts).site wires root
local notation "origin" => (⟨id,id⟩ : NativeClockPhysical.Path clock clock)

local notation "zone" => NativeColdBuild.full size
local notation "memory" => NativeCappedFenceCache.data (code).depth (code).program
local notation "history" => NativeCappedTimelyReceipt.History loc
local notation "above" => NativeCappedFrontierFloor.Above
local notation "physical" => NativeColdPhysical.physical

def Bounded (opening floor : ℝ) (st : Session) :=
  history opening (physical st.state) ∧ (∀a,above a floor st.state) ∧
    NativeActivePropagation.LiteralOffers business loc (physical st.state) ∧
    ∃mask,NativeCappedFenceSweep.Bank slot st.state mask ∧ ∀mem,st.cache=some mem→(memory mem).Current zone mask

theorem opened (j : Nat) (z : ℝ) (covered : (frame j).slice.Contains z) :
    Bounded P r saved i z (frame j).slice.lower (begin_ z (plan).cap) := by
  have inside := (NativeBranchPieceScan.contains plan _ _).mp covered
  refine ⟨⟨⟨fun _ => rfl,fun _ h => by cases h⟩,fun _ h => by cases h,fun _ h => by cases h⟩,
    fun _ _ => covered.1.trans inside.2.2,(fun _ h => by cases h),fun _ => False,(NativeColdPhysical.first slot _).2,?_⟩
  intro mem present
  obtain rfl := Option.some.inj present
  exact NativeCappedFenceCache.initial _ _ _ (NativeOrdinaryTimelyCalls.fits P r saved i) z (NativeCappedRoots.whole _)

theorem eligible (j : Nat) (within : j<ticks) (st : Session) (xs : List Rec) (opening : ℝ)
    (paid : ∀z∈xs,(frame j).slice.lower≤z.floor) (well : ready st)
    (current : NativeOrdinaryResumeExhaustion.Eligible P r saved i j st)
    (before : Bounded P r saved i opening (frame j).slice.lower st) :
    Bounded P r saved i opening (frame j).slice.rightCut.endpoint (step_ st (frame j) (xs.map Receipt.toSeed)) := by
  obtain ⟨old,front,literal,mask,bank,fenced⟩ := before
  obtain ⟨_,cache,present,request⟩ := current
  let zs := xs.map Receipt.toSeed
  let live := zs.foldl (NativeOrdinaryService.offer slot) st.state
  let window : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell (frame j)⟩
  let callback := NativeCappedKernel.callback slot loc business
  let job := NativeOrdinaryMeteredJob.action graph (pts).site wires root 0 source_ names addr slot directory
    (code).leaders (code).program window cache live
  let result := step_ st (frame j) zs
  have fresh : ∀e∈zs,(frame j).slice.lower≤e.floor := by
    intro e occurs
    obtain ⟨z,listed,rfl⟩ := List.mem_map.mp occurs
    exact paid z listed
  have init := NativeOrdinaryIngressFrontier.batch slot loc opening (frame j).slice.lower st.state zs fresh old front
  have stored : NativeCappedFenceSweep.Bank slot live mask := by
    have go (ys : List (Seed K)) (s : S) (b : NativeCappedFenceSweep.Bank slot s mask) :
        NativeCappedFenceSweep.Bank slot (ys.foldl (NativeOrdinaryService.offer slot) s) mask := by
      induction ys generalizing s with
      | nil => exact b
      | cons z ys ih => exact ih _ (NativeColdOffers.current slot _ _ b.1 b.2)
    exact go zs st.state bank
  have fed := NativeOrdinaryFinishedSamples.fed slot st.state zs
  have balance := well.2
  rw [←fed.1] at balance
  have actual : (result.state,result.cache)=NativeCappedKernel.run slot (code).leaders callback
      (code).depth (code).program window origin cache live := by
    unfold result NativeOrdinaryService.step NativeOrdinaryService.advance
    rw [present]
    change (job.eval st.counts).1=_
    rw [(job.correct st.counts balance trivial).1,NativeCappedKernel.physical]
  let property := fun s : S => history opening (physical s) ∧ NativeActivePropagation.LiteralOffers business loc (physical s)
  have inv : ∀x a,names x=some a→addr a=x := by
    intro x a at_
    obtain rfl := Option.some.inj at_
    exact NativeOrdinaryAddresses.inverse tree all_ x
  have law : NativeCappedFrontierDispatch.Business slot names addr callback property :=
    ⟨NativeCappedVisitor.physical slot loc business,NativeCappedFenceExecution.physical slot loc business,
      NativeCappedFrontierFloor.physical slot loc business,inv,
      fun drops old => ⟨NativeCappedTimelyReceipt.shrink loc opening drops old.1,
        NativeOrdinaryLiteralReceipts.shrink business loc drops old.2⟩,
      fun x _ cmd cuts s old floor => by
        have progress := NativeCappedTimelyReceipt.leaf loc opening business
          (NativeOrdinaryWireRegistration.registered graph (pts).site wires root 0 source_)
          (NativeOrdinaryWireRegistration.injective root 0 source_) slot x cmd cuts s old.1 floor
        exact ⟨⟨progress.1,NativeOrdinaryLiteralReceipts.leaf business loc slot x cmd cuts s old.2⟩,progress.2⟩⟩
  have room := (NativeOrdinaryExteriorHistory.bounds P r saved j within).2.1
  have yes : NativeCappedChildService.Request slot (code).leaders (code).depth (code).program names shape
      (parent j) cache live.store.machine.finished := fed.2.symm ▸ request
  have back := NativeCappedFrontierExecution.run slot (code).leaders names addr callback property law
    (code).depth (code).program zone names shape (NativeOrdinaryTemporalProgram.layout local_ conn src 0 4 (by decide) q pos span)
    (NativeOrdinaryTimelyCalls.fits P r saved i) window origin (fun _ => rfl) (fun _ _ => rfl) cache live
    mask stored (fenced cache present) room yes (fun a _ => init.2 a) ⟨init.1,NativeOrdinaryLiteralReceipts.seeded business loc slot st.state zs literal⟩
  have spatial := NativeCappedFenceExecution.run slot (code).leaders callback (NativeCappedFenceExecution.physical slot loc business)
    (code).depth (code).program zone (NativeOrdinaryTimelyCalls.fits P r saved i) window origin cache live mask stored (fenced cache present)
  rw [←actual] at back spatial
  obtain ⟨next,bank',_,fences'⟩ := spatial
  exact ⟨back.1.1,fun a => back.2 a ⟨addr a,congrArg some (NativeClippedRowPayments.named tree all_ a)⟩,back.1.2,next,bank',fences'⟩

end UndirectedSSSP.NativeOrdinaryReceiptBarrier
