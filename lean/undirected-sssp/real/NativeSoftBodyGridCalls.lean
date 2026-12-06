import NativeSoftBodyScopedBoundary
import NativeSoftBodyTimelineReceipts

/-! Invert an actual visit tape occurrence to the frame and selected
child call that produced it, including the child's actual starting serial. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGridCalls
open scoped NNReal
open NativeSoftBodyFrameTimeline (Tape concat mapped)
open NativeSoftBodyClockTimeline (walk serial)
open NativeSoftBodyPacketDescent (Call)
open NativeSoftBodyActualTimeline (liftChild)
open NativeColdProgram (Program Group Saved Loop)
open NativeClockMachine (Frame)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open MarkTree (Site)
open NativeCutPatches (Visit)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable {h k : Nat} {full t : MarkTree.Tree ℝ}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full)
variable (family : Site full → GraphRows G point)
variable (g : Group G pts h (Program G pts h k) t)

private theorem serial_mem (xs : List X) (plan : X → Tape t) (serial_ : Nat) (v : Visit t)
    (present : v∈(serial (xs.map plan)) serial_) : ∃x∈xs,∃n,v∈plan x n := by
  induction xs generalizing serial_ with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_append.mp present with hit|tail
    · exact ⟨a,List.mem_cons_self,serial_,hit⟩
    · obtain ⟨x,mem,n,hit⟩ := ih _ tail
      exact ⟨x,List.mem_cons_of_mem _ mem,n,hit⟩

variable {M : Type}
variable (srv : (f : Frame g.width) → NativeColdOrder.Service A T full h g.count M)
local notation "Hit" => NativeCappedCallTrace.Call A T M full h g.count

theorem walk_mem (emit : Frame g.width → Hit → Tape t) (fs : List (Frame g.width))
    (sc : Loop A T full h g.count M) (n : Nat) (v : Visit t)
    (found : v∈walk (fun f => NativeCappedProgram.frames slots leaders g.gaps g.directory srv [f])
      (fun f s => serial ((NativeSoftBodySweepTimeline.selections slots leaders g f (srv f) s).map (emit f))) fs sc n) :
    ∃f∈fs,∃e,(f,e)∈NativeCappedCallTrace.frames g.directory slots leaders g.gaps srv fs sc ∧ ∃j,v∈emit f e j := by
  induction fs generalizing sc n with
  | nil => contradiction
  | cons f fs ih =>
    rcases List.mem_append.mp found with first|tail
    · obtain ⟨e,seen,start,entry⟩ := serial_mem _ _ _ _ first
      exact ⟨f,List.mem_cons_self,e,List.mem_append_left _ (List.mem_map.mpr ⟨e,seen,rfl⟩),start,entry⟩
    · obtain ⟨q,mem,e,hit,j,inside⟩ := ih _ _ tail
      exact ⟨q,List.mem_cons_of_mem _ mem,e,List.mem_append_right _ hit,j,inside⟩

theorem selected (a : Call (k+1) (Sum.inr g : Program G pts h (k+1) t) T full) (n : Nat) (v : Visit t)
    (found : v∈NativeSoftBodyActualTimeline.run slots leaders loc family (k+1) (.inr g) a.call.window a.call.path a.input a.call.before n) :
    ∃f∈(NativeSoftBodyPacketDescent.visit g a).frames,
      ∃(e : NativeCappedCallTrace.Call A T (NativeCappedChildService.Memo g) full h g.count),
        (f,e)∈NativeCappedCallTrace.frames g.directory slots leaders g.gaps
          (NativeSoftBodyActualTimeline.service slots leaders loc family g a.call.path)
          (NativeSoftBodyPacketDescent.visit g a).frames (NativeSoftBodyPacketDescent.start g a) ∧
        ∃j inner,inner∈NativeSoftBodyActualTimeline.run slots leaders loc family k (g.child e.memo.1)
          ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route e.memo.1) a.call.path) e.memo.2 e.before j ∧
          v=NativeSoftBodyWarmTimeline.lift (NativeCappedPatchedPaths.down f (g.route e.memo.1) (NativeCappedPatchedPaths.origin t)) inner := by
  let emit (f : Frame g.width) (x : NativeCappedCallTrace.Call A T (NativeCappedChildService.Memo g) full h g.count) :=
    liftChild (g.route x.memo.1) f (NativeSoftBodyActualTimeline.run slots leaders loc family k (g.child x.memo.1)
      ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (g.route x.memo.1) a.call.path) x.memo.2 x.before)
  obtain ⟨f,hf,e,called,j,inside⟩ := walk_mem slots leaders g
    (NativeSoftBodyActualTimeline.service slots leaders loc family g a.call.path) emit
    (NativeSoftBodyPacketDescent.visit g a).frames (NativeSoftBodyPacketDescent.start g a) n v found
  obtain ⟨inner,seen,same⟩ := List.mem_map.mp inside
  exact ⟨f,hf,e,called,j,inner,seen,same.symm⟩

end UndirectedSSSP.NativeSoftBodyGridCalls
