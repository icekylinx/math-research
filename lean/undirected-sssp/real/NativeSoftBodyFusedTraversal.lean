import NativeSoftBodyFusedProgram
import NativeSoftBodyMeasuredFrames

/-! The retained capped evaluator writes one shared parent register when it
serves a child and one leaf register at an observation. The parent and
child identifiers come from the existing physical compiler's packet. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedTraversal
open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head)
open NativeCappedFrameQuery (Live)
open NativeCappedPatchedPaths (Position down)
open NativeSoftBodyFusedProgram (Matches Bridge TerminalAt childId)
open NativeSoftBodyFusedFrames (Ledger put)
open NativeColdBuild (Packet)
open NativeColdProgram (Program Terminal Window Saved Loop Local fresh fee retain)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyObservedPath (Packed)
open NativeClockMachine (Frame)
open NativeColdOrder (Service)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativeCutTable (Face fromCell)
open NativeCutPatches (Path)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Before (id : Nat) (old now : Array Face) := ∀i,i<id → now[i]?=old[i]?

structure Cursor (root : View A none full) (v : View A tag t) (id parent room : Nat) where
  pos : Position full t
  buf : Ledger
  space : buf.frames.size=room
  aligned : ∀(data : Array Face) (q : Path t),Before id buf.frames data → Live data v q parent →
    Live data root (pos.frame.wrap q) 0

def origin (root : View A none full) (room : Nat) : Cursor root root 0 0 room :=
  ⟨NativeCappedPatchedPaths.origin full,⟨Array.replicate room ⟨⟨0,false⟩,⟨0,false⟩,0⟩,0⟩,by simp,fun _ _ _ live => live⟩

variable {id parent : Nat}

def child {root : View A none full} {v : View A tag t} {head : Head A u} (c : Cursor root v id parent room)
    (f : Frame w) (route : NativeColdTerminal.Route w t u) (i : Nat) (edge : Bridge v head route id parent)
    (space : id<room) (later : id<i) : Cursor root (head.view (p:=some w)) i id room := by
  let next := put c.buf id (fromCell f.slice)
  have write := NativeSoftBodyFusedFrames.put_exact c.buf id (fromCell f.slice) (by simpa only [c.space] using space)
  refine ⟨down f route c.pos,next,(Array.size_setIfInBounds ..).trans c.space,?_⟩
  intro data q unchanged live
  obtain ⟨path,valid,wrap⟩ := edge.frames full f c.pos data q ((unchanged id later).trans write.2.1) live
  rw [wrap]
  exact c.aligned data path (fun j lt => (unchanged j (lt.trans later)).trans (write.2.2 j (Nat.ne_of_lt lt))) valid

def terminal (c : Cursor root v id parent room) (cut : NativeCuts.Cut ℝ) : Ledger := put c.buf id ⟨cut,cut,cut.endpoint⟩

theorem observed {root : View A none full} {v : View A tag (.vertex b)} (c : Cursor root v id parent room)
    (good : TerminalAt (.leaf b) v id) (space : id<room) (cut : NativeCuts.Cut ℝ) :
    Live (terminal c cut).frames root (NativeCappedPatchedPaths.leaf c.pos cut) 0 := by
  obtain ⟨rank,a,rfl⟩ := good
  have write := NativeSoftBodyFusedFrames.put_exact c.buf id (⟨cut,cut,cut.endpoint⟩ : Face) (by simpa only [c.space] using space)
  exact c.aligned _ (.leaf b cut) (fun j lt => write.2.2 j (Nat.ne_of_lt lt)) (.leaf cut write.2.1)

variable {A T V I U : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (root : View A none full) (room : Nat) (table : Array (Option (Packet G pts)))

abbrev Leaf (ctx : Context (Log A T full) U) := ∀{b : Bool} {tag : Option ℝ} {v : View A tag (.vertex b)}
    (win : Window) {id parent} (c : Cursor root v id parent room) (_fit : TerminalAt (.leaf b) v id) (_space : id<room) (_occurs : Packed c.pos win.2) (s : State A T full h),
    Action ctx (log s) issued (NativeCappedKernel.terminal business (.leaf b) win c.pos.native s)

variable (leaf : Leaf (h:=h) business root room ctx)

def finish (t : Terminal sub) (win : Window) (c : Cursor root v id parent room) (space : id<room)
    (fit : TerminalAt t v id) (within : Packed c.pos win.2) (s : State A T full h) :
    Action ctx (log s) issued (NativeCappedKernel.terminal business t win c.pos.native s) := by
  cases t with
  | quiet => exact NativeCappedAuxSweep.pure issued (s,none)
  | leaf => exact leaf win c fit space within s

/-- The real clock visit is available before its first selected child.
The input state follows the same auxiliary-state order as later callbacks. -/
def Generated (span : ℝ) (p : NativeClockMachine.Parent tag) (prior : Option NativeClockMachine.Memo)
    (visit : NativeClockMachine.Visit w) : Prop :=
  ∃(pos : 0<w) (quote_ : Unit→Option ℝ),
    visit=NativeClockMachine.enter w pos span p prior quote_

abbrev Open (ctx : Context (Log A T full) U) := ∀{w : ℝ} {tag : Option ℝ}, Nat → Nat → (span : ℝ) → (p : NativeClockMachine.Parent tag) →
    (prior : Option NativeClockMachine.Memo) → (v : NativeClockMachine.Visit w) → Generated span p prior v → (s : State A T full h) →
    Action ctx (log s) (fun _ : Unit => log s) ()

def meteredWith (report : NativeSoftBodyMeasuredFrames.Post ctx) (begin_ : Open (h:=h) ctx) : (k : Nat) → {t : Tree} → (p : Program G pts h k t) → (win : Window) →
    {tag : Option ℝ} → {v : View A tag t} → {id parent : Nat} → (c : Cursor root v id parent room) →
    Matches table room k p v id parent → Packed c.pos win.2 → (cache : Saved k p) → (s : State A T full h) →
    Action ctx (log s) issued (NativeCappedKernel.run slots leaders business k p win c.pos.native cache s)
  | 0,_,p,win,_,_,_,_,c,ok,within,_,s => finish business root room leaf p win c ok.1 ok.2 within s
  | _+1,_,.inl p,win,_,_,_,_,c,ok,within,_,s => finish business root room leaf p win c ok.1 ok.2 within s
  | k+1,_,.inr g,win,_,_,id,parent,c,ok,within,old,s => by
    let latest := NativeCappedProgram.refresh g.range old.cursor old.first win.2.lo s
    let span := NativeClockMachine.enter g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)
    let serve : (f : Frame g.width) → Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) := fun f =>
      ⟨fun p => ⟨p.index,fresh k (g.child p.index) p.key⟩,fun _ val live =>
        let output := NativeCappedKernel.run slots leaders business k (g.child val.1) ⟨_,.localCell f⟩
          (NativeColdTerminal.descend f (g.route val.1) c.pos.native) val.2 live
        (output.1,output.2.map (fun a => ⟨val.1,a⟩))⟩
    let go (f : Frame g.width) (mem : f∈span.frames) (i) (val : (i : Fin (g.count+1)) × Saved k (g.child i)) (live) :
        Action ctx (log live) issued ((serve f).visit i val live) := by
      let next := childId table id val.1.val
      let head := Classical.choose (ok.2 val.1)
      have checked := Classical.choose_spec (ok.2 val.1)
      have same : next=head.id := checked.1
      let cursor := child c f (g.route val.1) next checked.2.2.1 ok.1 (same.symm ▸ checked.2.1)
      have inFrame := (NativeClockMachine.ordered g.width g.positive g.reserve win.2 old.cursor (fun _ => some latest.1)).inside f mem
      have visited : Packed cursor.pos (.localCell f) :=
        NativeSoftBodyObservedPath.packed_down f (g.route val.1) c.pos within inFrame.1 inFrame.2.1 inFrame.2.2
      let action := meteredWith report begin_ k (g.child val.1) ⟨_,.localCell f⟩ cursor (same.symm ▸ checked.2.2.2) visited val.2 live
      let back (out : State A T full h × Option (Saved k (g.child val.1))) :
          State A T full h × Option ((i : Fin (g.count+1)) × Saved k (g.child i)) :=
        (out.1,out.2.map (fun a => ⟨val.1,a⟩))
      have ref := NativeCappedPatchedPaths.down_exact f (g.route val.1) c.pos
      change Action ctx (log live) issued (back (NativeCappedKernel.run slots leaders business k _ _ _ _ live))
      exact NativeSoftBodyMeasuredFrames.redirect (NativeCappedAuxSweep.map action issued back (fun _ => rfl))
        (congrArg (fun path => back (NativeCappedKernel.run slots leaders business k (g.child val.1)
          ⟨_,.localCell f⟩ path val.2 live)) ref)
    let start := fee s (1+latest.2+span.tested+span.setup+span.probes)
    let end_ := NativeSoftBodyMeasuredFrames.frames slots leaders report g.gaps g.directory serve span.frames go ⟨start,old.opened,old.items⟩
    let close (out : Loop A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i))) :
        State A T full h × Option (Local h g.count _) :=
      (out.physical,if retain span.saved then some ⟨latest.1,span.saved,out.opened,out.items⟩ else none)
    exact NativeCappedAuxSweep.bind (begin_ id parent g.reserve win.2 old.cursor span ⟨g.positive,_,rfl⟩ s) (fun _ =>
      NativeCappedAuxSweep.map end_ issued close (fun _ => rfl))

def runWith (begin_ : Open (h:=h) ctx) : (k : Nat) → {t : Tree} → (p : Program G pts h k t) → (win : Window) →
    {tag : Option ℝ} → {v : View A tag t} → {id parent : Nat} → (c : Cursor root v id parent room) →
    Matches table room k p v id parent → Packed c.pos win.2 → (cache : Saved k p) → (s : State A T full h) →
    Action ctx (log s) issued (NativeCappedKernel.run slots leaders business k p win c.pos.native cache s) :=
  meteredWith slots leaders business root room table leaf (NativeSoftBodyMeasuredFrames.silent ctx) begin_

def run (k : Nat) {t : Tree} (p : Program G pts h k t) (win : Window)
    {tag : Option ℝ} {v : View A tag t} {id parent : Nat} (c : Cursor root v id parent room)
    (ok : Matches table room k p v id parent) (within : Packed c.pos win.2) (cache : Saved k p) (s : State A T full h) :
    Action ctx (log s) issued (NativeCappedKernel.run slots leaders business k p win c.pos.native cache s) :=
  runWith slots leaders business root room table leaf (fun _ _ _ _ _ _ _ s => NativeCappedAuxSweep.pure (fun _ : Unit => log s) ())
    k p win c ok within cache s

end UndirectedSSSP.NativeSoftBodyFusedTraversal
