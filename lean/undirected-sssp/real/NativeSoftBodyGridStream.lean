import NativeSoftBodySpacedTree

/-! A complete retained packet stream preserves both the pending
nominal coordinate and the initialization link to its parent's grid.
The next child gets its own parent grid from the actual emitted frame. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGridStream
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeColdProgram (Program Window Saved Group)
open NativeSoftBodyPacketStream (Turn Slot Chain)
open NativeSoftBodyPacketDescent (Call Stream children visit)
open NativeSoftBodyPacketLifetime (stamp published)
open NativeSoftBodyPacketAtlas (Row Report)
open NativeSoftBodyGridMemo (Frames Valid ParentGrid)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {h k : Nat} {full t : MarkTree.Tree ℝ}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (g : Group G pts h (Program G pts h k) t)
local notation "P" => (Sum.inr g : Program G pts h (k+1) t)

def Incoming {program : Program G pts h k t} (base : Option Row) (tag : Option ℝ) (xs : List (Call k program T full)) : Prop :=
  ∀a∈xs,a.call.window.1=tag ∧ ParentGrid base a.call.window.2

theorem walk (base : Option Row) (tag : Option ℝ) (xs : List (Call (k+1) P T full))
    (chain : Chain s xs ending) (rule : NativeSoftBodyGridInterval.Rule tag g.width g.reserve)
    (real : ∀a∈xs,NativeSoftBodyPacketDescent.Real slots leaders business (k+1) P a)
    (incoming : Incoming base tag xs)
    (resident : ∀c,s=.resident c → ∀m,c.cursor=some m → Valid base g.width m) :
    ∀a∈xs,Frames base g.width (visit g a) := by
  induction chain with
  | stop => simp
  | @next old a xs end_ allowed _ ih =>
    obtain ⟨label,on⟩ := incoming a List.mem_cons_self
    have prior : ∀m,a.input.cursor=some m → Valid base g.width m := by
      cases old with
      | retired => contradiction
      | virgin =>
        obtain ⟨z,eq⟩ := (real a List.mem_cons_self).2 allowed
        rw [eq];intro m none;contradiction
      | resident c => rw [allowed.2];exact resident c rfl
    have here := NativeSoftBodyGridMemo.visit g.width g.positive g.reserve a.call.window.2 a.input.cursor
      (fun _ => some (NativeCappedProgram.refresh g.range a.input.cursor a.input.first a.call.window.2.lo a.call.before).1)
      on (label ▸ rule) prior
    have preserved (c : Saved (k+1) P) (out : a.output=some c) : c.cursor=(visit g a).saved := by
      rw [(real a List.mem_cons_self).1] at out
      simp only [NativeCappedKernel.run] at out
      split at out
      · obtain rfl := Option.some.inj out;rfl
      · contradiction
    have rest := ih (fun b hb => real b (List.mem_cons_of_mem _ hb)) (fun b hb => incoming b (List.mem_cons_of_mem _ hb)) (by
      intro c resident
      cases h : a.output with
      | none => rw [h] at resident;contradiction
      | some m =>
        rw [h] at resident
        obtain rfl := Slot.resident.inj resident
        intro v good
        exact here.saved v ((preserved m h).symm.trans good))
    intro b member
    exact (List.mem_cons.mp member).elim (fun eq => eq ▸ here) (rest b)

theorem checked (base : Option Row) (tag : Option ℝ) (xs : List (Call (k+1) P T full))
    (stream : Stream slots leaders business (k+1) P xs) (rule : NativeSoftBodyGridInterval.Rule tag g.width g.reserve)
    (incoming : Incoming base tag xs) : ∀a∈xs,Frames base g.width (visit g a) := by
  obtain ⟨⟨s,chain⟩,real⟩ := stream
  exact walk slots leaders business g base tag xs chain rule real incoming (by simp)

private theorem frame_in (srv : (f : NativeClockMachine.Frame g.width) →
    NativeColdOrder.Service A T full h g.count M) (i : Fin (g.count+1))
    (fs : List (NativeClockMachine.Frame g.width)) (sc : NativeColdProgram.Loop A T full h g.count M)
    (z : Turn M (NativeClockMachine.Frame g.width × NativeCappedCallTrace.Call A T M full h g.count))
    (mem : z∈NativeSoftBodyPacketStream.frames slots leaders g.gaps g.directory srv i fs sc) : z.call.1∈fs := by
  induction fs generalizing sc with
  | nil => contradiction
  | cons f fs ih =>
    rcases List.mem_append.mp mem with start|tail
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp start
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ tail)

variable (table : Array (Option (NativeColdBuild.Packet G pts))) (lookup : Nat → Option Row)
theorem descend {id : Nat} (base : Option Row) (xs : List (Call (k+1) P T full))
    (frames : ∀a∈xs,Frames base g.width (visit g a)) (i : Fin (g.count+1))
    (posted : ∀j r,Report slots leaders business table (k+1) P id xs j r → lookup j=some r) :
    Incoming (lookup id) (some g.width) (xs.flatMap (children slots leaders business g i)) := by
  intro x present
  obtain ⟨a,seen,xmem⟩ := List.mem_flatMap.mp present
  obtain ⟨z,member,rfl⟩ := List.mem_map.mp xmem
  have parentFrame := frame_in slots leaders g _ i _ _ z member
  obtain ⟨m,issued,grid,cap⟩ := (frames a seen).emitted z.call.1 parentFrame
  have put := posted id (g.width,stamp m) (.inl ⟨rfl,rfl,a,seen,congrArg (Option.map stamp) issued⟩)
  exact ⟨rfl,stamp m,put,grid,cap⟩

end UndirectedSSSP.NativeSoftBodyGridStream
