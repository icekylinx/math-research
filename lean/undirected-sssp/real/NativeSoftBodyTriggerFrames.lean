import NativeSoftBodyCallbackTrigger

/-! A selected physical frame that writes a permanent packet row leaves
that row present on return from the entire suspended frame sequence. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyTriggerFrames
open scoped NNReal
open NativeCappedAuxSweep (Action Context log issued)
open NativeSoftBodyCallbackInvariant (Safe)
open NativeSoftBodyCallbackTrigger (Hit Wins)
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

theorem frame_in (fs : List (Frame w)) (tail : Loop A T full h m M) {x e}
    (listed : (x,e)∈NativeCappedCallTrace.frames d slots leaders c services fs tail) : x∈fs := by
  induction fs generalizing tail with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_append.mp listed with same|rest
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp same
      exact List.mem_cons.mpr (.inl (congrArg Prod.fst eq).symm)
    · exact List.mem_cons_of_mem _ (ih _ rest)

theorem fired (fs : List (Frame w))
    (callback : ∀f∈fs,∀i memo s,Action ctx (log s) issued ((services f).visit i memo s))
    (s : Loop A T full h m M)
    (kept : ∀f (hf : f∈fs) e,(f,e)∈NativeCappedCallTrace.frames d slots leaders c services fs s →
      Safe (services f) (callback f hf) P e)
    (found : ∃f,∃hf : f∈fs,∃e,(f,e)∈NativeCappedCallTrace.frames d slots leaders c services fs s ∧
      Wins (services f) (callback f hf) P e) :
    Hit P (NativeSoftBodyAuxProgram.frames slots leaders c d services fs callback s) := by
  induction fs generalizing s with
  | nil => simp at found
  | cons f fs ih =>
    obtain ⟨x,hx,e,where_,hit⟩ := found
    apply NativeSoftBodyCallbackTrigger.sequence
    rcases List.mem_append.mp where_ with first|later
    · obtain ⟨z,called,pair⟩ := List.mem_map.mp first
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      left;constructor
      · unfold NativeCappedAuxProgram.one
        apply NativeSoftBodyCallbackTrigger.mapped
        apply NativeSoftBodyCallbackTrigger.sweep
        · intro e listed
          exact kept _ List.mem_cons_self e (List.mem_append_left _ (List.mem_map.mpr ⟨e,listed,rfl⟩))
        · exact ⟨_,called,hit⟩
      · apply NativeSoftBodyCallbackFrames.frames
        exact fun z hz e mem => kept _ (List.mem_cons_of_mem _ hz) e (List.mem_append_right _ mem)
    · right
      apply ih
      · exact fun z hz e mem => kept _ (List.mem_cons_of_mem _ hz) e (List.mem_append_right _ mem)
      · exact ⟨x,frame_in slots leaders c d services fs _ later,e,later,hit⟩

theorem redirected {ctx : Context K U} {start : K} {see : X → K} {x y : X}
    (Q : U → Prop) (op : Action ctx start see x) (same : x = y) (hit : Hit Q op) :
    Hit Q (NativeSoftBodyMeasuredFrames.redirect op same) := by
  subst y
  exact hit

/-- A writing callback still establishes the property when frame accounting is silent. -/
theorem firedSilent (fs : List (Frame w))
    (callback : ∀f∈fs,∀i memo s,Action ctx (log s) issued ((services f).visit i memo s))
    (s : Loop A T full h m M)
    (kept : ∀f (hf : f∈fs) e,(f,e)∈NativeCappedCallTrace.frames d slots leaders c services fs s →
      Safe (services f) (callback f hf) P e)
    (found : ∃f,∃hf : f∈fs,∃e,(f,e)∈NativeCappedCallTrace.frames d slots leaders c services fs s ∧
      Wins (services f) (callback f hf) P e) :
    Hit P (NativeSoftBodyMeasuredFrames.frames slots leaders (NativeSoftBodyMeasuredFrames.silent ctx) c d services fs callback s) := by
  induction fs generalizing s with
  | nil => simp at found
  | cons f fs ih =>
    obtain ⟨x,hx,e,where_,hit⟩ := found
    apply NativeSoftBodyCallbackTrigger.sequence
    rcases List.mem_append.mp where_ with first|later
    · obtain ⟨z,called,pair⟩ := List.mem_map.mp first
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      left;constructor
      · unfold NativeSoftBodyMeasuredFrames.one
        apply NativeSoftBodyCallbackTrigger.sequence
        left
        constructor
        · apply NativeSoftBodyCallbackTrigger.sweep
          · intro e listed
            exact kept _ List.mem_cons_self e (List.mem_append_left _ (List.mem_map.mpr ⟨e,listed,rfl⟩))
          · exact ⟨_,called,hit⟩
        · apply NativeSoftBodyCallbackInvariant.mapped
          exact fun _ _ _ held => held
      · apply NativeSoftBodyCallbackFrames.silent
        exact fun z hz e mem => kept _ (List.mem_cons_of_mem _ hz) e (List.mem_append_right _ mem)
    · right
      apply ih
      · exact fun z hz e mem => kept _ (List.mem_cons_of_mem _ hz) e (List.mem_append_right _ mem)
      · exact ⟨x,frame_in slots leaders c d services fs _ later,e,later,hit⟩

end UndirectedSSSP.NativeSoftBodyTriggerFrames
