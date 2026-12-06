import NativeSoftBodyAuxProgram
import NativeCappedCallTrace

/-! Post the probe and opening counts from the accumulator returned by a
physical sweep before this frame discards it. Each failed selector query
is paid once, also when a retained interval survives several frames. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeSoftBodyMeasuredFrames
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log snapshot issued bind)
open NativeCappedAuxProgram (loopLog)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdProgram (Loop fee)
open NativeClockMachine (Frame)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeColdOrder (Acc Service)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)

abbrev Post (ctx : Context K U) := (misses : Nat) → (k : K) → Action ctx k (fun _ : Unit => k) ()

def silent (ctx : Context K U) : Post ctx := fun _ k => NativeCappedAuxSweep.pure (fun _ : Unit => k) ()

def carrying (ctx : Context K U) : Context K (U×Nat) := ⟨ctx.allowed,fun k u => ctx.ready k u.1⟩

def lift {ctx : Context K U} {k : K} {see : X→K} {ref : X} (action : Action ctx k see ref) :
    Action (carrying ctx) k see ref :=
  ⟨fun u => let out := action.eval u.1; (out.1,out.2,u.2),action.prior,
    fun u good allow => action.correct u.1 good allow⟩

def redirect {ctx : Context K U} {k : K} {see : X→K} {x y : X}
    (op : Action ctx k see x) (same : x=y) : Action ctx k see y :=
  ⟨op.eval,fun allow => op.prior (same.symm ▸ allow),fun u ready allow =>
    let ok := op.correct u ready (same.symm ▸ allow)
    ⟨ok.1.trans same,same ▸ ok.2⟩⟩

def count (ctx : Context K U) : Post (carrying ctx) := fun paid _ =>
  ⟨fun u => ((),u.1,u.2+paid),id,fun _ good _ => ⟨rfl,good⟩⟩

variable {A T V I U M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
  {ctx : Context (Log A T full) U}
  (slots : Handles A h) (leaders : Array (Index h)) (report : Post ctx)

def one (c : Children G pts m) (d : Directory h m) (f : Frame w) (serve : Service A T full h m M)
    (visit : ∀i memo s,Action ctx (log s) issued (serve.visit i memo s)) (s : Loop A T full h m M) :
    Action ctx (loopLog s) loopLog (NativeCappedProgram.frames slots leaders c d (fun _ => serve) [f] s) := by
  let step : NativeCappedSweep.Step A T full h m := NativeColdForce.step slots leaders c d f
  let start : Acc A T full h m M := ⟨s.physical,s.opened,[],0,0,0,0⟩
  have stable (r bits live) : log (step r bits live).physical=log live := by
    have same := NativeCappedKeyDrops.step slots c d f leaders r bits live
    exact Prod.ext same.samples same.book
  let finish (o : Acc A T full h m M) : Loop A T full h m M :=
    let items := o.reverse.reverse
    ⟨fee o.state (1+s.items.length+o.served+items.length),o.opened,items⟩
  exact bind (NativeCappedAuxSweep.sweep step stable d serve visit s.items start)
    (fun o => NativeCappedAuxSweep.map (report (o.probes-o.starts) (snapshot o)) loopLog (fun _ => finish o) (fun _ => rfl))

def frames (c : Children G pts m) (d : Directory h m) (serve : (f : Frame w) → Service A T full h m M) :
    (fs : List (Frame w)) →
    (∀f∈fs,∀i memo s,Action ctx (log s) issued ((serve f).visit i memo s)) →
    (s : Loop A T full h m M) → Action ctx (loopLog s) loopLog
      (NativeCappedProgram.frames slots leaders c d serve fs s)
  | [],_,s => NativeCappedAuxSweep.pure loopLog s
  | f::fs,visit,s =>
    bind (one slots leaders report c d f (serve f) (visit f List.mem_cons_self) s)
      (frames c d serve fs (fun x mem => visit x (List.mem_cons_of_mem _ mem)))

theorem receipt (c : Children G pts m) (d : Directory h m) (f : Frame w) (serve : Service A T full h m M)
    (s : Loop A T full h m M) :
    let got := NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d serve s.items s.opened s.physical
    got.1.probes-got.1.starts=NativeCappedProbeCounts.cold got.2 := by
  intro got
  have eq := (NativeCappedProbeCounts.actual d serve slots leaders c f s.items s.opened s.physical).1
  change got.1.probes=got.1.starts+NativeCappedProbeCounts.cold got.2 at eq
  omega

end UndirectedSSSP.NativeSoftBodyMeasuredFrames
