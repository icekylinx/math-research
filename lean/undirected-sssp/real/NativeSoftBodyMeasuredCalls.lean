import NativeSoftBodyMeasuredSweep

/-! The actual per-frame counter adds the surviving cold ranges and the
recursive charges of the child invocations issued on that frame. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeSoftBodyMeasuredCalls
open scoped NNReal
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeColdOrder (Acc Service)
open NativeColdPivot (Directory)
open NativeColdProgram (Loop)
open NativeClockMachine (Frame)
open NativeCappedAuxSweep (Context Log Action log issued)
open NativeSoftBodyMeasuredFrames (carrying count)
open NativeSoftBodyAuxCharges (Pays bindAt)
open NativeCappedCallTrace (Call)
open NativeGapRelease (Children)
open OriginalOutput (Graph)
variable {A T V I M U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
  {ctx : Context (Log A T full) U} (slots : Handles A h) (leaders : Array (Index h))
  (c : Children G pts m) (d : Directory h m) (serve : Frame w→Service A T full h m M)
local notation "step" => NativeColdForce.step slots leaders c d
local notation "ledger" => NativeCappedProbeLedger.ledger slots leaders c d serve
local notation "advance" => NativeCappedProbeLedger.advance slots leaders c d serve
local notation "childCalls" => NativeCappedCallTrace.frames d slots leaders c serve

def misses : List (Frame w)→Loop A T full h m M→Nat
  | [],_ => 0
  | f::fs,s =>
    let next := advance ⟨s,{}⟩ f
    NativeCappedProbeCounts.cold next.current.items+misses fs next.current

theorem recorded (fs : List (Frame w)) (s : NativeCappedProbeLedger.Observation A T M full h m) :
    (ledger fs s).counts.surviving=s.counts.surviving+misses slots leaders c d serve fs s.current := by
  induction fs generalizing s with
  | nil => simp [NativeCappedProbeLedger.ledger,misses]
  | cons f fs ih =>
    change (ledger fs (advance s f)).counts.surviving=_
    rw [ih]
    exact Nat.add_assoc .. 

variable (cost : Frame w×Call A T M full h m→Nat)

theorem one (f : Frame w) (visit : ∀i memo s,Action (carrying ctx) (log s) issued ((serve f).visit i memo s))
    (charge : ∀i memo s,Pays (visit i memo s) (cost (f,⟨i,memo,s⟩))) (s : Loop A T full h m M) :
    Pays (NativeSoftBodyMeasuredFrames.one slots leaders (count ctx) c d f (serve f) visit s)
      (((NativeCappedCallTrace.frame (step f) d (serve f) s.items s.opened s.physical).map (fun call => cost (f,call))).sum+
        NativeCappedProbeCounts.cold (advance ⟨s,{}⟩ f).current.items) := by
  let hit := NativeCappedSweep.frame (step f) d (serve f) s.items s.opened s.physical
  have exact_ : hit.1.probes-hit.1.starts=NativeCappedProbeCounts.cold (advance ⟨s,{}⟩ f).current.items :=
    NativeSoftBodyMeasuredFrames.receipt slots leaders c d f (serve f) s
  rw [←exact_]
  unfold NativeSoftBodyMeasuredFrames.one
  apply bindAt
  · apply NativeSoftBodyMeasuredSweep.swept (step f) _ d (serve f) visit (fun call => cost (f,call)) charge
  · apply NativeSoftBodyAuxCharges.map
    exact NativeSoftBodyAuxCharges.count _

theorem frames (fs : List (Frame w))
    (visit : ∀f∈fs,∀i memo s,Action (carrying ctx) (log s) issued ((serve f).visit i memo s))
    (charge : ∀f hf i memo s,Pays (visit f hf i memo s) (cost (f,⟨i,memo,s⟩))) (s : Loop A T full h m M) :
    Pays (NativeSoftBodyMeasuredFrames.frames slots leaders (count ctx) c d serve fs visit s)
      (misses slots leaders c d serve fs s+((childCalls fs s).map cost).sum) := by
  induction fs generalizing s with
  | nil => exact NativeSoftBodyAuxCharges.pure _ _
  | cons f fs ih =>
    let next := advance ⟨s,{}⟩ f
    have front := one slots leaders c d serve cost f (visit f List.mem_cons_self) (charge f List.mem_cons_self) s
    let tail := fun x hx => visit x (List.mem_cons_of_mem f hx)
    have back := ih tail (fun x hx => charge x (List.mem_cons_of_mem f hx)) next.current
    have both := bindAt (NativeSoftBodyMeasuredFrames.one slots leaders (count ctx) c d f (serve f) (visit f List.mem_cons_self) s)
      (fun live => NativeSoftBodyMeasuredFrames.frames slots leaders (count ctx) c d serve fs tail live) front back
    simp only [NativeSoftBodyMeasuredFrames.frames, misses, NativeCappedCallTrace.frames,
      List.map_append, List.sum_append, List.map_map, Function.comp_def]
    simpa only [next, NativeCappedProgram.frames, List.foldl_cons, List.foldl_nil,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using both

end UndirectedSSSP.NativeSoftBodyMeasuredCalls
