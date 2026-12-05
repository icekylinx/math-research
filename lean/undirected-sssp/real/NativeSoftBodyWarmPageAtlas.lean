import NativeSoftBodyHeaderFields
import NativeSoftBodyCallbackFrames

/-! Relate the permanent header page transported by the production callbacks
to the unique packet rows of the same recursive run. No hypothetical calls
or user-supplied history enter the root theorem. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmPageAtlas
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyFusedTraversal (Cursor)
open NativeSoftBodyFusedProgram (Matches TerminalAt)
open NativeSoftBodyWarmProgram (Select observing opening Resident)
open NativeSoftBodyHeaderFields (Agrees)
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyPacketEvidence (Active)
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
variable (leaf : Select business root room ctx) (lookup : Nat → Option Row)

variable (P : U → Prop)

def SafeLeaves (leaf : Select business root room ctx) :=
  ∀ {b tag} {v : View A tag (.vertex b)} win {id parent} (c : Cursor root v id parent room) fit space within s bank,
    Agrees lookup bank → Keeps P (leaf win c fit space within s bank)

def Invariant (r : Resident U room) := Agrees lookup r.page ∧ P r.base

omit [DecidableEq A] in
private theorem done_ (leaves : SafeLeaves business root room lookup P leaf) (t : Terminal sub) (win : Window) {v : View A tag sub} {id parent : Nat}
    (c : Cursor root v id parent room) (space : id<room) (fit : TerminalAt t v id)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (s : State A T full h) :
    Keeps (Invariant room lookup P)
      (NativeSoftBodyFusedTraversal.finish business root room (observing business root room leaf) t win c space fit within s) := by
  cases t with
  | quiet => exact fun _ _ _ held => held
  | leaf b =>
    intro live ok allowed held
    exact ⟨held.1,leaves win c fit space within s live.page held.1 live.base ok.1 allowed held.2⟩

theorem guarded (leaves : SafeLeaves business root room lookup P leaf) (k : Nat) {t} (p : Program G pts h k t) (win : Window) {v : View A tag t} {id parent : Nat}
    (c : Cursor root v id parent room) (ok : Matches table room k p v id parent)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k p) (s : State A T full h)
    (active : Active slots leaders business table (fun i r => lookup i=some r) k p id win c.pos.native cache s) :
    Keeps (Invariant room lookup P)
      (NativeSoftBodyWarmProgram.run slots leaders business root room table leaf k p win c ok within cache s) := by
  induction k generalizing t tag id parent win s with
  | zero => exact done_ business root room leaf lookup P leaves p win c ok.1 ok.2 within s
  | succ k ih =>
    cases p with
    | inl t => exact done_ business root room leaf lookup P leaves t win c ok.1 ok.2 within s
    | inr g =>
      unfold NativeSoftBodyWarmProgram.run
      unfold NativeSoftBodyFusedTraversal.runWith
      rw [NativeSoftBodyFusedTraversal.meteredWith.eq_3]
      apply NativeSoftBodyCallbackInvariant.sequence
      · intro live ready allowed held
        refine ⟨?_,held.2⟩
        apply NativeSoftBodyHeaderFields.written _ _ held.1
        · intro m saved
          apply NativeSoftBodyPacketEvidence.opening slots leaders business table _ g active
          exact congrArg (Option.map NativeSoftBodyPacketLifetime.stamp) saved
        · intro cold m saved
          apply NativeSoftBodyColdFloor.opened win.2 g.positive g.reserve
            (fun _ => some (NativeCappedProgram.refresh g.range cache.cursor cache.first win.2.lo s).1)
          change (NativeClockMachine.enter g.width g.positive g.reserve win.2 cache.cursor _).saved=some m at saved
          simpa only [cold] using saved
      · apply NativeSoftBodyCallbackInvariant.mapped
        apply NativeSoftBodyCallbackFrames.frames
        intro f hf e selected
        obtain ⟨_,called⟩ := NativeSoftBodyPacketEvidence.child slots leaders business table _ g active f e selected
        unfold NativeSoftBodyCallbackInvariant.Safe
        dsimp only
        apply NativeSoftBodyCallbackInvariant.transferred
        · rw [NativeCappedPatchedPaths.down_exact]
        apply NativeSoftBodyCallbackInvariant.mapped
        apply ih
        simpa only [NativeSoftBodyFusedTraversal.child,NativeCappedPatchedPaths.down_exact] using called

theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) {v : View A tag t} {id parent : Nat}
    (c : Cursor root v id parent room) (ok : Matches table room k p v id parent)
    (within : NativeSoftBodyObservedPath.Packed c.pos win.2) (cache : Saved k p) (s : State A T full h)
    (active : Active slots leaders business table (fun i r => lookup i=some r) k p id win c.pos.native cache s) :
    Keeps (fun r => Agrees lookup r.page)
      (NativeSoftBodyWarmProgram.run slots leaders business root room table leaf k p win c ok within cache s) := by
  intro live ok_ allowed held
  have trivial_ : SafeLeaves business root room lookup (fun _ : U => True) leaf :=
    by unfold SafeLeaves Keeps; intros; trivial
  exact (guarded slots leaders business root room table leaf lookup _ trivial_ k p win c ok within cache s active
    live ok_ allowed ⟨held,trivial⟩).1

end UndirectedSSSP.NativeSoftBodyWarmPageAtlas
