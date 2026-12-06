import NativeSoftBodyPacketEvidence

/-! Every published packet stamp has an actual earlier first save in
the same packet stream. This includes stamps reported by a warm resume. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyColdBirth
open scoped NNReal
open NativeSoftBodyPacketStream (Slot Turn Chain)
open NativeSoftBodyPacketDescent (Call Stream)
open NativeSoftBodyPacketLifetime (previous published Stamp)
open NativeColdProgram (Program fresh)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)

private theorem birth {s t : Slot M} {xs : List (Turn M C)} (chain : Chain s xs t) (prior : M→Option X)
    (publish : Turn M C→Option X)
    (first : ∀a∈xs,a.fresh=true → prior a.input=none)
    (returns : ∀a∈xs,∀m,a.output=some m → prior m=publish a)
    (initial : ∀m,s=.resident m → prior m=none)
    (someone : ∃a∈xs,(publish a).isSome=true) :
    ∃a∈xs,prior a.input=none ∧ (publish a).isSome=true := by
  induction chain with
  | stop => simp at someone
  | @next s a xs t step tail ih =>
    have old : prior a.input=none := by
      cases s with
      | virgin => exact first a List.mem_cons_self step
      | retired => contradiction
      | resident m => exact step.2 ▸ initial m rfl
    cases saved : publish a with
    | some m => exact ⟨a,List.mem_cons_self,old,by simp [saved]⟩
    | none =>
      have reached : ∃b∈xs,(publish b).isSome=true := by
        obtain ⟨b,mem,on⟩ := someone
        rcases List.mem_cons.mp mem with rfl|mem
        · rw [saved] at on;contradiction
        · exact ⟨b,mem,on⟩
      obtain ⟨b,inside,start,visible⟩ := ih (fun z mem => first z (List.mem_cons_of_mem _ mem))
        (fun z mem => returns z (List.mem_cons_of_mem _ mem)) (by
          intro m held
          cases out : a.output with
          | none => simp [NativeSoftBodyPacketStream.finish,out] at held
          | some q =>
            obtain rfl : q=m := Slot.resident.inj (by simpa only [NativeSoftBodyPacketStream.finish,out] using held)
            exact (returns a List.mem_cons_self _ out).trans saved) reached
      exact ⟨b,List.mem_cons_of_mem _ inside,start,visible⟩

theorem opened (k : Nat) {t} (p : Program G pts h k t) (xs : List (Call k p T full))
    (chronology : Stream slots leaders business k p xs) (stamp : Stamp)
    (seen : ∃a∈xs,published k p a.call.window a.input a.call.before=some stamp) :
    ∃a∈xs,previous k p a.input=none ∧ published k p a.call.window a.input a.call.before=some stamp := by
  obtain ⟨⟨s,walk⟩,real⟩ := chronology
  have start (a : Call k p T full) (mem : a∈xs) (new_ : a.fresh=true) : previous k p a.input=none := by
    obtain ⟨z,eq⟩ := (real a mem).2 new_
    rw [eq]
    cases k with
    | zero => rfl
    | succ k => cases p <;> rfl
  obtain ⟨x,hx,mark⟩ := seen
  let issued := fun a : Call k p T full => published k p a.call.window a.input a.call.before
  obtain ⟨y,hy,first,on⟩ := birth walk (previous k p) issued start (fun a mem m got =>
    NativeSoftBodyPacketLifetime.saved slots leaders business k p a.call.window a.call.path a.input a.call.before m
      ((real a mem).1.symm.trans got)) (fun _ eq => by contradiction) ⟨x,hx,by simp [issued,mark]⟩
  obtain ⟨m,saved⟩ := Option.isSome_iff_exists.mp on
  obtain ⟨fixed,one⟩ := NativeSoftBodyPacketDescent.uniform slots leaders business k p xs ⟨⟨s,walk⟩,real⟩
  exact ⟨y,hy,first,saved.trans ((one y hy m saved).symm.trans (one x hx stamp mark))⟩

end UndirectedSSSP.NativeSoftBodyColdBirth
