import NativeCappedListDebit
import NativeCappedRecursiveProbes

/-! Telescope the actual child invocations of all frames of a group.
The administrative fee between frames cannot increase any child
balance, and the result uses the native final open bits and hot list. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedFramesDebit
open scoped NNReal
open NativeColdOrder (Item Service)
open NativeColdProgram (Loop fee)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdPivot (Directory)
open NativeClockGaps (Anchors)
open NativeClockMachine (Frame)
open NativeCappedCallTrace (Call)
open NativeCappedRecursiveCredit (active dormant)
open NativeCappedCallDebit (Lower Paid bill)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : NativeGapRelease.Children G pts m) (d : Directory h m)
variable (serve : Frame w → Service A T tree h m M)
variable (limit : Fin (m+1) → ℝ) (value : M → State A T tree h → ℝ)
variable (cost : Frame w → Call A T M tree h m → ℝ)
variable (decrease : ∀memo {s t},Lower s t→value memo t≤value memo s)
variable (drop : ∀f i memo s,Lower s ((serve f).visit i memo s).1)
variable (birth : ∀f p s,value ((serve f).first p) s≤limit p.index)

def children (s : Loop A T tree h m M) := dormant limit s.opened + active (fun x => value x s.physical) s.items

include decrease drop birth in
theorem frames (fs : List (Frame w)) (s : Loop A T tree h m M)
    (valid : ∀x∈NativeCappedCallTrace.frames d slots leaders c serve fs s,Paid value (cost x.1) (serve x.1) x.2) :
    let hits := NativeCappedCallTrace.frames d slots leaders c serve fs s
    let out := NativeCappedProgram.frames slots leaders c d serve fs s
    (hits.map (fun e => cost e.1 e.2)).sum + children limit value out ≤ children limit value s := by
  induction fs generalizing s with
  | nil => exact zero_add _ |>.le
  | cons f fs ih =>
    let act : NativeCappedSweep.Step A T tree h m := NativeColdForce.step slots leaders c d f
    let hits := NativeCappedCallTrace.frame act d (serve f) s.items s.opened s.physical
    let out := NativeCappedSweep.frame act d (serve f) s.items s.opened s.physical
    let later := (NativeCappedProbeLedger.advance slots leaders c d serve ⟨s,{}⟩ f).current
    have paid : NativeCappedCallDebit.All value (cost f) (serve f) hits := by
      intro e mem
      exact valid (f,e) (List.mem_append_left _ (List.mem_map.mpr ⟨e,mem,rfl⟩))
    have local_ := NativeCappedListDebit.frame limit value (cost f) (serve f) decrease (drop f) act d
      (fun r b live => (NativeCappedMarks.actual slots c d f leaders r b live).2)
      (fun r b live => (NativeCappedKeyDrops.step slots c d f leaders r b live).keys)
      (birth f) s.items s.opened s.physical paid
    have second := ih later (fun e mem => valid e (List.mem_append_right _ mem))
    have fee_ : active (fun x => value x later.physical) later.items ≤ active (fun x => value x out.1.state) out.2 :=
      NativeCappedRecursiveCredit.active_mono _ _ (fun x => decrease x (show Lower out.1.state later.physical from fun _ => le_rfl)) _
    have next : bill (cost f) hits + children limit value later≤children limit value s :=
      (add_le_add_right (add_le_add_right fee_ _) _).trans local_.2
    let tail := NativeCappedCallTrace.frames d slots leaders c serve fs later
    change (((hits.map fun e => (f,e))++tail).map fun e => cost e.1 e.2).sum+children limit value _≤_
    have total : (((hits.map fun e => (f,e))++tail).map fun e => cost e.1 e.2).sum =
        bill (cost f) hits+(tail.map fun e => cost e.1 e.2).sum := by simp [bill,Function.comp_def]
    rw [total]
    change (tail.map fun e => cost e.1 e.2).sum+children limit value (NativeCappedProgram.frames slots leaders c d serve fs later)≤_ at second
    change bill (cost f) hits+(tail.map fun e => cost e.1 e.2).sum+children limit value (NativeCappedProgram.frames slots leaders c d serve fs later)≤_
    linarith

end UndirectedSSSP.NativeCappedFramesDebit
