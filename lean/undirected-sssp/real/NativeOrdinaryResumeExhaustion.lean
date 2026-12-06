import NativeOrdinaryFinishedSamples
import NativeOrdinaryDistributedCalls
import NativeClippedRowPayments

/-! Fresh selected prices and immediately resumed exterior cells close
the true physical cursor, producing an archived sample for every named
handle at the final return. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryResumeExhaustion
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
local notation "origin" => (NativeCappedPatchedPaths.origin clock).native

def Eligible (j : Nat) (s : Session) :=
  NativeOrdinaryFinishedSamples.Marked s.state ∧ ∃ cache, s.cache=some cache ∧
    NativeCappedChildService.Request slot (code).leaders (code).depth (code).program names shape
      (parent j) cache s.state.store.machine.finished

theorem opening (j : Nat) (lo : ℝ) (within : (frame j).slice.Contains lo) :
    Eligible P r saved i j (begin_ lo (plan).cap) := by
  constructor
  · intro a finished
    cases finished
  · exact ⟨_,rfl,Or.inl ⟨lo,rfl,within,fun _ _ => rfl⟩⟩

theorem nextEdge (j : Nat) (more : j+1<ticks) :
    (frame j).slice.rightCut.endpoint=(frame (j+1)).slice.lower := by
  have next := (NativeOrdinaryExteriorHistory.bounds P r saved (j+1) more).1
  change _=(NativeOrdinaryExteriorHistory.window P r saved (j+1)).1
  rw [next]
  have rank : j+1≤ticks-1 := by omega
  have aligned : (j:ℝ)*(plan).width+(plan).width=((j+1:Nat):ℝ)*(plan).width := by push_cast;ring
  have paid : (j:ℝ)*(plan).width+(plan).width≤(plan).cap :=
    aligned.le.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast rank) (plan).positive.le).trans_eq
      (NativeOrdinaryExteriorHistory.endTime P r saved))
  rw [←aligned]
  change (NativeLocalCursor.cell (frame j).active (frame j).nominal (frame j).lo (frame j).hi).rightCut.endpoint=_
  rw [NativeCappedContacts.upper]
  change min ((j:ℝ)*(plan).width+(plan).width)
    (min ((j:ℝ)*(plan).width+(plan).width) (plan).cap)=_
  rw [min_eq_left paid,min_self]

theorem finalCell (j : Nat) (last : j=ticks-1) : (frame j).slice.Contains (frame j).cap := by
  subst j
  apply (NativeBranchPieceScan.contains plan _ _).mpr
  rw [NativeOrdinaryExteriorHistory.endTime]
  exact ⟨le_rfl,lt_add_of_pos_right _ (plan).positive,le_rfl⟩

theorem call (j : Nat) (within : j<ticks) (st : Session) (xs : List Rec)
    (ready_ : ready st) (live_ : Eligible P r saved i j st) :
    let out := step_ st (frame j) (xs.map Receipt.toSeed)
    (out.cache=none → ∀ a : Fin K, ∃o∈out.state.samples,o.handle=a) ∧
      (j=ticks-1 → out.cache=none) ∧
      (out.cache.isSome → Eligible P r saved i (j+1) out) := by
  obtain ⟨marked,cache,hCache,request⟩ := live_
  let f := frame j
  let seeds := xs.map Receipt.toSeed
  let live := seeds.foldl (NativeOrdinaryService.offer slot) st.state
  let win : NativeColdProgram.Window := ⟨some (q:ℝ),.localCell f⟩
  let job := NativeOrdinaryMeteredJob.action graph (pts).site wires root 0 source_ names addr slot directory
    (code).leaders (code).program win cache live
  have same := NativeOrdinaryFinishedSamples.fed slot st.state seeds
  have bal := ready_.2
  rw [←same.1] at bal
  let out := step_ st f seeds
  have actual : (out.state,out.cache)=NativeCappedKernel.run slot (code).leaders (NativeCappedKernel.callback slot loc business)
      (code).depth (code).program win origin cache live := by
    change ((step_ st f seeds).state,(step_ st f seeds).cache)=_
    unfold NativeOrdinaryService.step NativeOrdinaryService.advance
    rw [hCache]
    change (job.eval st.counts).1=_
    rw [(job.correct st.counts bal trivial).1,NativeCappedKernel.physical]
  have request_ : NativeCappedChildService.Request slot (code).leaders (code).depth (code).program names shape
      (parent j) cache live.store.machine.finished := same.2.symm ▸ request
  have well := NativeCappedExhaustion.run slot (code).leaders (NativeCappedKernel.callback slot loc business) names
    (NativeCappedVisitor.physical slot loc business) (code).depth (code).program names shape win origin
    (fun _ => rfl) cache live (NativeOrdinaryExteriorHistory.bounds P r saved j within).2.1 request_
  rw [←actual] at well
  have observed := NativeOrdinaryFinishedSamples.step local_ conn src 0 4 (by decide) q pos span st f seeds ready_ marked
  have all (gone : out.cache=none) (a : Fin K) : ∃o∈out.state.samples,o.handle=a := by
    have done_ := well.done_ gone a ⟨addr a,congrArg some (NativeClippedRowPayments.named tree all_ a)⟩
    exact List.mem_map.mp (observed _ done_)
  have final (last : j=ticks-1) : out.cache=none := by
    apply well.final
    have yes : NativeColdForce.finalCell f=true := by simpa [NativeColdForce.finalCell] using finalCell P r saved j last
    simp [win,NativeColdObservation.limit] <;> exact yes
  refine ⟨all,final,?_⟩
  intro some_
  obtain ⟨mem,kept⟩ := Option.isSome_iff_exists.mp some_
  have more : j+1<ticks := by
    by_contra! over
    have last : j=ticks-1 := by omega
    rw [final last] at kept
    contradiction
  refine ⟨observed,mem,kept,.inr ?_⟩
  have parked := well.saved mem kept
  change NativeCappedShape.Valid _ _ _ _ _ _ (frame (j+1)).slice.lower (plan).cap _ _
  rw [←nextEdge P r saved j more]
  exact parked

end UndirectedSSSP.NativeOrdinaryResumeExhaustion
