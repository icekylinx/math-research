import NativeSoftBodyCallbackInvariant
import NativeSoftBodyMeasuredFrames

/-! Carry the invariant across the exact sequence of physical frames.
The frame and the incoming heap state in each premise are both drawn
from the actual capped dispatch, including preceding children. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyCallbackFrames
open scoped NNReal
open NativeCappedAuxSweep (Action Context log issued)
open NativeSoftBodyCallbackInvariant (Keeps Safe)
open NativeClockMachine (Frame)
open NativeColdOrder (Service)
open NativeColdProgram (Loop)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T M U V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {ctx : Context (NativeCappedAuxSweep.Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : NativeGapRelease.Children G pts m)
variable (d : Directory h m) (services : Frame w → Service A T full h m M) (P : U → Prop)

theorem frames (fs : List (Frame w))
    (callback : ∀f∈fs,∀i memo s,Action ctx (log s) issued ((services f).visit i memo s))
    (s : Loop A T full h m M)
    (selected : ∀f (hf : f∈fs) e,(f,e)∈NativeCappedCallTrace.frames d slots leaders c services fs s →
      Safe (services f) (callback f hf) P e) :
    Keeps P (NativeSoftBodyAuxProgram.frames slots leaders c d services fs callback s) := by
  induction fs generalizing s with
  | nil => exact fun _ _ _ held => held
  | cons f fs ih =>
    apply NativeSoftBodyCallbackInvariant.sequence
    · unfold NativeCappedAuxProgram.one
      apply NativeSoftBodyCallbackInvariant.mapped
      apply NativeSoftBodyCallbackInvariant.sweep
      intro e listed
      apply selected f List.mem_cons_self
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨e,listed,rfl⟩
    · apply ih
      intro x found e listed
      exact selected x (List.mem_cons_of_mem _ found) e (List.mem_append_right _ listed)

theorem redirected {ctx : Context K U} {start : K} {see : X→K} {x y : X} (Q : U→Prop)
    (op : Action ctx start see x) (same : x=y) (h : Keeps Q op) :
    Keeps Q (NativeSoftBodyMeasuredFrames.redirect op same) := by
  subst y
  exact h

theorem silent (fs : List (Frame w))
    (callback : ∀f∈fs,∀i memo s,Action ctx (log s) issued ((services f).visit i memo s))
    (s : Loop A T full h m M)
    (selected : ∀f (hf : f∈fs) e,(f,e)∈NativeCappedCallTrace.frames d slots leaders c services fs s →
      Safe (services f) (callback f hf) P e) :
    Keeps P (NativeSoftBodyMeasuredFrames.frames slots leaders (NativeSoftBodyMeasuredFrames.silent ctx)
      c d services fs callback s) := by
  induction fs generalizing s with
  | nil => exact fun _ _ _ held => held
  | cons f fs ih =>
    apply NativeSoftBodyCallbackInvariant.sequence
    · unfold NativeSoftBodyMeasuredFrames.one
      apply NativeSoftBodyCallbackInvariant.sequence
      · apply NativeSoftBodyCallbackInvariant.sweep
        intro e listed
        apply selected f List.mem_cons_self
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨e,listed,rfl⟩
      · apply NativeSoftBodyCallbackInvariant.mapped
        exact fun _ _ _ held => held
    · apply ih
      intro x found e listed
      exact selected x (List.mem_cons_of_mem _ found) e (List.mem_append_right _ listed)

end UndirectedSSSP.NativeSoftBodyCallbackFrames
