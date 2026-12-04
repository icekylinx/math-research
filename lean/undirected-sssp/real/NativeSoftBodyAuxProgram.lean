import NativeCappedAuxProgram
import NativeCappedKernel

/-! Run an online auxiliary callback through the whole persistent capped
program. Its physical state, recursive child cache and work counters
are certified together against the original interpreter. The compiled
leaf receives the range patch path of its own original tree site. -/
noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeSoftBodyAuxProgram
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log snapshot issued bind)
open NativeCappedPatchedPaths (Position)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Terminal Window Saved Loop Local fresh fee retain)
open NativeClockMachine (Frame)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeColdOrder (Acc Service)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph)
variable {A T V I U M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable {ctx : Context (Log A T full) U}
variable (slots : Handles A h) (leaders : Array (Index h))

variable (business : NativeCappedKernel.Visitor A T full h)
abbrev Leaf (ctx : Context (Log A T full) U) := ∀{b : Bool} (w : Window) (pos : Position full (.vertex b)) (s : State A T full h),
    Action ctx (log s) issued (NativeCappedKernel.terminal business (.leaf b) w pos.native s)
variable (leaf : Leaf (h:=h) business ctx)

def terminal (term : Terminal t) (w : Window) (pos : Position full t) (s : State A T full h) :
    Action ctx (log s) issued (NativeCappedKernel.terminal business term w pos.native s) := by
  cases term with
  | quiet => exact NativeCappedAuxSweep.pure issued (s,none)
  | leaf b => exact leaf w pos s

def run : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → (w : Window) → (pos : Position full t) →
    (cache : Saved k p) → (s : State A T full h) →
    Action ctx (log s) issued (NativeCappedKernel.run slots leaders business k p w pos.native cache s)
  | 0,_,p,w,pos,_,s => terminal business leaf p w pos s
  | _+1,_,.inl p,w,pos,_,s => terminal business leaf p w pos s
  | k+1,_,.inr g,w,pos,old,s => by
    let latest := NativeCappedProgram.refresh g.range old.cursor old.first w.2.lo s
    let span := NativeClockMachine.enter g.width g.positive g.reserve w.2 old.cursor (fun _ => some latest.1)
    let serve : (f : Frame g.width) → Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) := fun f =>
      ⟨fun p => ⟨p.index,fresh k (g.child p.index) p.key⟩,fun _ v live =>
        let output := NativeCappedKernel.run slots leaders business k (g.child v.1) ⟨_,.localCell f⟩
          (NativeColdTerminal.descend f (g.route v.1) pos.native) v.2 live
        (output.1,output.2.map (fun a => ⟨v.1,a⟩))⟩
    let go (f : Frame g.width) (i) (v : (i : Fin (g.count+1)) × Saved k (g.child i)) (live) :
        Action ctx (log live) issued ((serve f).visit i v live) := by
      let below := NativeCappedPatchedPaths.down f (g.route v.1) pos
      let action := run k (g.child v.1) ⟨_,.localCell f⟩ below v.2 live
      let back (out : State A T full h × Option (Saved k (g.child v.1))) :
          State A T full h × Option ((i : Fin (g.count+1)) × Saved k (g.child i)) :=
        (out.1,out.2.map (fun a => ⟨v.1,a⟩))
      have ref := NativeCappedPatchedPaths.down_exact f (g.route v.1) pos
      change Action ctx (log live) issued (back (NativeCappedKernel.run slots leaders business k _ _ _ _ live))
      rw [←ref]
      exact NativeCappedAuxSweep.map action issued back (fun _ => rfl)
    let start := fee s (1+latest.2+span.tested+span.setup+span.probes)
    let end_ := NativeCappedAuxProgram.frames slots leaders g.gaps g.directory serve go span.frames ⟨start,old.opened,old.items⟩
    let finish (v : Loop A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i))) :
        State A T full h × Option (Local h g.count _) :=
      (v.physical,if retain span.saved then some ⟨latest.1,span.saved,v.opened,v.items⟩ else none)
    exact NativeCappedAuxSweep.map end_ issued finish (fun _ => rfl)

end UndirectedSSSP.NativeSoftBodyAuxProgram
