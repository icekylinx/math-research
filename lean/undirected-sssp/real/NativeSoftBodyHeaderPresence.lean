import NativeSoftBodyWarmPageAtlas
import NativeSoftBodyFirstSave
import NativeSoftBodyTriggerFrames

/-! A first save in the real capped call trace really allocates the
indexed header. The row remains readable through the remainder of the
outer visit, independently of the leaf transaction's auxiliary state. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeSoftBodyHeaderPresence
open scoped NNReal
open NativeCappedAuxSweep (Context Log)
open NativeSoftBodyWarmProgram (Select Resident Page write)
open NativeSoftBodyFusedTraversal (Cursor)
open NativeSoftBodyFusedProgram (Matches)
open NativeSoftBodyCallbackInvariant (Keeps)
open NativeSoftBodyCallbackTrigger (Hit)
open NativeSoftBodyFirstSave (Writes)
open NativeColdProgram (Program Window Saved)
open NativeColdPhysical (State)
open NativeColdGeometry (View)
open NativeColdBuild (Packet)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeColdOffers (Handles)
open OriginalOutput (Graph)
variable {A T V I U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {h room : Nat} {full : MarkTree.Tree ℝ} {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (root : View A none full) (table : Array (Option (Packet G pts))) (leaf : Select business root room ctx)
variable (j : Fin room)

def Present (j : Fin room) (r : Resident U room) := (r.page.headers.get j).isSome=true

private theorem kept (bank : Page room) (id : Nat) (p : NativeClockMachine.Parent tag) (prior : Option NativeClockMachine.Memo)
    (v : NativeClockMachine.Visit w) (held : (bank.headers.get j).isSome=true) :
    ((write id p prior v bank).headers.get j).isSome=true := by
  obtain ⟨h,old⟩ := Option.isSome_iff_exists.mp held
  rw [NativeSoftBodyWarmProgram.permanent id p prior v bank j h old];rfl

private theorem fresh (bank : Page room) (p : NativeClockMachine.Parent tag) (v : NativeClockMachine.Visit w)
    (saved : v.saved.isSome=true) : ((write j.val p none v bank).headers.get j).isSome=true := by
  obtain ⟨memo,created⟩ := Option.isSome_iff_exists.mp saved
  cases old : bank.headers.get j with
  | some h => exact kept j bank j.val p none v (by simp [old])
  | none =>
    simp only [write,created,dite_eq_left j.isLt,old,Option.isNone_none,ite_true]
    rw [show (bank.headers.set j.val _ j.isLt).get j=_ from Vector.getElem_set_self j.isLt]
    rfl

def Covers (lookup : Nat → Option NativeSoftBodyPacketAtlas.Row) (page : Page room) :=
  ∀id row,lookup id=some row → ∃i : Fin room,i.val=id ∧ (page.headers.get i).isSome=true

theorem inRoom (k : Nat) {t} (p : Program G pts h k t) (win : Window) {v : View A tag t} {id parent : Nat}
    (ok : Matches table room k p v id parent) (path : NativeClockPhysical.Path full t)
    (cache : Saved k p) (s : State A T full h) (target : Nat)
    (born : Writes slots leaders business table k p id win path cache s target) : target<room := by
  induction k generalizing t tag id parent win s with
  | zero => contradiction
  | succ k ih =>
    cases p with
    | inl => contradiction
    | inr g =>
      rcases born with ⟨rfl,_,_⟩|⟨f,e,_,child⟩
      · exact ok.space
      · obtain ⟨hd,num,_,_,valid⟩ := ok.children e.memo.1
        rw [←num] at valid
        exact ih (g.child e.memo.1) _ valid _ _ _ child

theorem persists (k : Nat) {t} (p : Program G pts h k t) (win : Window) {v : View A tag t} {id parent : Nat}
    (c : Cursor root v id parent room) (ok : Matches table room k p v id parent)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k p) (s : State A T full h) :
    Keeps (Present j) (NativeSoftBodyWarmProgram.run slots leaders business root room table leaf k p win c ok within cache s) := by
  induction k generalizing t tag id parent win s with
  | zero => cases p <;> exact fun _ _ _ held => held
  | succ k ih =>
    cases p with
    | inl e => cases e <;> exact fun _ _ _ held => held
    | inr g =>
      unfold NativeSoftBodyWarmProgram.run
      rw [NativeSoftBodyFusedTraversal.runWith.eq_3]
      apply NativeSoftBodyCallbackInvariant.sequence
      · intro r _ _ held
        exact kept j r.page id _ _ _ held
      · apply NativeSoftBodyCallbackInvariant.mapped
        apply NativeSoftBodyCallbackFrames.frames
        intro f _ e _
        unfold NativeSoftBodyCallbackInvariant.Safe
        dsimp only
        apply NativeSoftBodyCallbackInvariant.transferred
        · rw [NativeCappedPatchedPaths.down_exact]
        apply NativeSoftBodyCallbackInvariant.mapped
        apply ih

theorem opened (k : Nat) {t} (p : Program G pts h k t) (win : Window) {v : View A tag t} {id parent : Nat}
    (c : Cursor root v id parent room) (ok : Matches table room k p v id parent)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k p) (s : State A T full h)
    (born : Writes slots leaders business table k p id win c.pos.native cache s j.val) :
    Hit (Present j) (NativeSoftBodyWarmProgram.run slots leaders business root room table leaf k p win c ok within cache s) := by
  induction k generalizing t tag id parent win s with
  | zero => contradiction
  | succ k ih =>
    cases p with
    | inl => contradiction
    | inr g =>
      unfold NativeSoftBodyWarmProgram.run
      rw [NativeSoftBodyFusedTraversal.runWith.eq_3]
      apply NativeSoftBodyCallbackTrigger.sequence
      rcases born with ⟨rfl,cold,saved⟩|⟨f,e,selected,wrote⟩
      · left
        constructor
        · intro r _ _
          change ((write j.val _ cache.cursor _ r.page).headers.get j).isSome=true
          rw [cold]
          apply fresh
          simpa only [NativeSoftBodyPacketDescent.visit,cold] using saved
        · apply NativeSoftBodyCallbackInvariant.mapped
          apply NativeSoftBodyCallbackFrames.frames
          intro f _ e _
          unfold NativeSoftBodyCallbackInvariant.Safe
          dsimp only
          apply NativeSoftBodyCallbackInvariant.transferred
          · rw [NativeCappedPatchedPaths.down_exact]
          apply NativeSoftBodyCallbackInvariant.mapped
          apply persists
      · right
        apply NativeSoftBodyCallbackTrigger.mapped
        apply NativeSoftBodyTriggerFrames.fired
        · intro f _ e _
          unfold NativeSoftBodyCallbackInvariant.Safe
          dsimp only
          apply NativeSoftBodyCallbackInvariant.transferred
          · rw [NativeCappedPatchedPaths.down_exact]
          apply NativeSoftBodyCallbackInvariant.mapped
          apply persists
        · have framed := NativeSoftBodyTriggerFrames.frame_in slots leaders g.gaps g.directory _ _ _ selected
          refine ⟨f,framed,e,selected,?_⟩
          unfold NativeSoftBodyCallbackTrigger.Wins
          dsimp only
          apply NativeSoftBodyCallbackTrigger.transferred
          · rw [NativeCappedPatchedPaths.down_exact]
          apply NativeSoftBodyCallbackTrigger.mapped
          apply ih
          simpa only [NativeSoftBodyFusedTraversal.child,NativeCappedPatchedPaths.down_exact] using wrote

end UndirectedSSSP.NativeSoftBodyHeaderPresence
