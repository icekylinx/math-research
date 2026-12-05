import NativeSoftBodyWarmProgram
import NativeSoftBodyCallbackFrames

/-! A resource invariant transported by the actual root callbacks.
Native group-clock writes preserve the base store; retained child services
can only change it through the leaf selected by that physical execution. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyCallbackBase
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyFusedTraversal (Cursor)
open NativeSoftBodyFusedProgram (Matches TerminalAt)
open NativeSoftBodyWarmProgram (Select observing opening Resident)
open NativeSoftBodyCallbackInvariant (Keeps)
open NativeColdPhysical (State)
open NativeColdProgram (Program Terminal Saved Window)
open NativeColdGeometry (View)
open NativeColdBuild (Packet)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {h : Nat} {full : MarkTree.Tree ℝ} {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (root : View A none full) (room : Nat) (table : Array (Option (Packet G pts)))
variable (leaf : Select business root room ctx)

variable (P : U → Prop)

def SafeLeaves (leaf : Select business root room ctx) :=
  ∀ {b tag} {v : View A tag (.vertex b)} win {id parent} (c : Cursor root v id parent room) fit space within s bank,
    Keeps P (leaf win c fit space within s bank)

def Invariant (r : Resident U room) := P r.base

omit [DecidableEq A] in
private theorem done_ (leaves : SafeLeaves business root room P leaf) (t : Terminal sub) (win : Window) {v : View A tag sub} {id parent : Nat}
    (c : Cursor root v id parent room) (space : id<room) (fit : TerminalAt t v id)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (s : State A T full h) :
    Keeps (Invariant room P)
      (NativeSoftBodyFusedTraversal.finish business root room (observing business root room leaf) t win c space fit within s) := by
  cases t with
  | quiet => exact fun _ _ _ held => held
  | leaf b =>
    intro live ok allowed held
    exact leaves win c fit space within s live.page live.base ok.1 allowed held

theorem guarded (leaves : SafeLeaves business root room P leaf) (k : Nat) {t} (p : Program G pts h k t) (win : Window) {v : View A tag t} {id parent : Nat}
    (c : Cursor root v id parent room) (ok : Matches table room k p v id parent)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k p) (s : State A T full h) :
    Keeps (Invariant room P)
      (NativeSoftBodyWarmProgram.run slots leaders business root room table leaf k p win c ok within cache s) := by
  induction k generalizing t tag id parent win s with
  | zero => exact done_ business root room leaf P leaves p win c ok.1 ok.2 within s
  | succ k ih =>
    cases p with
    | inl t => exact done_ business root room leaf P leaves t win c ok.1 ok.2 within s
    | inr g =>
      unfold NativeSoftBodyWarmProgram.run
      unfold NativeSoftBodyFusedTraversal.runWith
      rw [NativeSoftBodyFusedTraversal.meteredWith.eq_3]
      apply NativeSoftBodyCallbackInvariant.sequence
      · intro live ready allowed held
        exact held
      · apply NativeSoftBodyCallbackInvariant.mapped
        apply NativeSoftBodyCallbackFrames.frames
        intro f hf e selected
        unfold NativeSoftBodyCallbackInvariant.Safe
        dsimp only
        apply NativeSoftBodyCallbackInvariant.transferred
        · rw [NativeCappedPatchedPaths.down_exact]
        apply NativeSoftBodyCallbackInvariant.mapped
        apply ih

end UndirectedSSSP.NativeSoftBodyCallbackBase
