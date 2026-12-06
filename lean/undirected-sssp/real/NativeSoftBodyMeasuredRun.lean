import NativeSoftBodyMeasuredWarm
import NativeSoftBodyMeasuredCalls
import NativeObservedRecursiveProbes

/-! The meter on the fused warm run returns the recursive debit of that
very invocation, including each resumed child at its actual incoming state. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeSoftBodyMeasuredRun
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdBuild (Packet)
open NativeColdProgram (Program Terminal Window Saved)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeClockMachine (Frame)
open NativeSplitBlocks (Index)
open NativeCappedAuxSweep (Context Log)
open NativeSoftBodyFusedTraversal (Cursor)
open NativeSoftBodyFusedProgram (Matches TerminalAt)
open NativeSoftBodyWarmProgram (Select context)
open NativeSoftBodyAuxCharges (Pays)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
variable {A T V I U : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
  {h : Nat} {ctx : Context (Log A T full) U} (slots : Handles A h) (leaders : Array (Index h))
  (loc : Addressing A T full) (rows : MarkTree.Site full→PhysicalBusiness.GraphRows G point)
  (root : View A none full) (room : Nat) (table : Array (Option (Packet G pts)))
local notation "business" => NativeObservedWaitingExecution.visitor slots loc rows
variable (leaf : Select (NativeObservedWaitingExecution.visitor slots loc rows) root room ctx)
local notation "callback" => NativeSoftBodyMeasuredWarm.leaf (business) root room leaf
local notation "meter" => NativeSoftBodyMeasuredFrames.count (context ctx room)
local notation "opened" => NativeSoftBodyMeasuredWarm.opened (ctx:=ctx) (h:=h) room
local notation "recorder" => NativeSoftBodyFusedTraversal.meteredWith slots leaders (business) root room table (callback) (meter) (opened)
local notation "cost" => NativeObservedRecursiveProbes.failed slots leaders loc rows

private theorem finish {t : Tree} (term : Terminal t) (win : Window) {tag : Option ℝ}
    {v : View A tag t} {id parent : Nat} (c : Cursor root v id parent room) (space : id<room)
    (fit : TerminalAt term v id) (inside : NativeSoftBodyObservedPath.Packed c.pos win.2) (s : State A T full h) :
    Pays (NativeSoftBodyFusedTraversal.finish (business) root room (callback) term win c space fit inside s) 0 := by
  cases term with
  | quiet => exact NativeSoftBodyAuxCharges.pure _ _
  | leaf => exact NativeSoftBodyAuxCharges.lift _

private theorem replace {K U X : Type} {ctx : Context K U} {k : K} {see : X→K} {ref : X}
    {op : NativeCappedAuxSweep.Action (NativeSoftBodyMeasuredFrames.carrying ctx) k see ref} {d e : Nat}
    (paid : Pays op d) (eq : d=e) : Pays op e := eq ▸ paid

theorem run : (k : Nat) → {t : Tree} → (p : Program G pts h k t) → (win : Window) →
    {tag : Option ℝ} → {v : View A tag t} → {id parent : Nat} → (c : Cursor root v id parent room) →
    (fit : Matches table room k p v id parent) → (inside : NativeSoftBodyObservedPath.Packed c.pos win.2) →
    (old : Saved k p) → (s : State A T full h) →
      Pays (recorder k p win c fit inside old s) (cost k p win c.pos.native old s)
  | 0,_,term,win,_,_,_,_,c,fit,inside,_,s => finish slots loc rows root room leaf term win c fit.1 fit.2 inside s
  | _+1,_,.inl term,win,_,_,_,_,c,fit,inside,_,s => finish slots loc rows root room leaf term win c fit.1 fit.2 inside s
  | k+1,_,.inr g,win,_,_,id,parent,c,fit,inside,old,s => by
    let latest := NativeCappedProgram.refresh g.range old.cursor old.first win.2.lo s
    let call := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
    let initial := NativeObservedGroupWaiting.initial g win old s
    let services := NativeCappedChildService.dispatch slots leaders g (business) c.pos.native
    let fee := fun (entry : Frame g.width × NativeCappedCallTrace.Call A T (NativeCappedChildService.Memo g) full h g.count) =>
      cost k (g.child entry.2.memo.1) ⟨_,.localCell entry.1⟩
        (NativeColdTerminal.descend entry.1 (g.route entry.2.memo.1) c.pos.native) entry.2.memo.2 entry.2.before
    let debit := NativeSoftBodyMeasuredCalls.misses slots leaders g.gaps g.directory services call.frames initial+
      ((NativeCappedCallTrace.frames g.directory slots leaders g.gaps services call.frames initial).map fee).sum
    rw [NativeSoftBodyFusedTraversal.meteredWith,NativeObservedRecursiveProbes.failed]
    refine replace (d:=0+debit) (NativeSoftBodyAuxCharges.bindAt (d:=0) (e:=debit) _ _ (NativeSoftBodyAuxCharges.lift _)
      (NativeSoftBodyAuxCharges.map _ _ _ _ ?_)) ?_
    · apply NativeSoftBodyMeasuredCalls.frames slots leaders g.gaps g.directory services fee call.frames
      intro f atF i val live
      apply NativeSoftBodyAuxCharges.redirect
      apply NativeSoftBodyAuxCharges.map
      dsimp only [fee]
      rw [←NativeCappedPatchedPaths.down_exact f (g.route val.1) c.pos]
      exact run k _ _ _ _ _ _ _
    · change 0+debit=
        (NativeCappedProbeLedger.ledger slots leaders g.gaps g.directory services call.frames ⟨initial,{}⟩).counts.surviving+_
      rw [NativeSoftBodyMeasuredCalls.recorded]
      simp only [debit, Nat.zero_add]
      rfl

theorem counted (leafRun : Select (business) root room ctx) (k : Nat) {t : Tree} (p : Program G pts h k t) (win : Window)
    {tag} {v : View A tag t} {id parent} (c : Cursor root v id parent room) (fit : Matches table room k p v id parent)
    (inside : NativeSoftBodyObservedPath.Packed c.pos win.2) (old : Saved k p) (s : State A T full h) :
    Pays (NativeSoftBodyMeasuredWarm.run slots leaders (business) root room table leafRun k p win c fit inside old s)
      (cost k p win c.pos.native old s) :=
  run slots leaders loc rows root room table leafRun k p win c fit inside old s

end UndirectedSSSP.NativeSoftBodyMeasuredRun
