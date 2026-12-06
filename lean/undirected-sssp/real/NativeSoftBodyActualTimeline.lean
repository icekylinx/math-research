import NativeSoftBodyClockTimeline
import NativeCappedCutExecution
import NativeObservedWaitingExecution

/-! The typed event tape of the actual capped interpreter with
address-selected passive rows. Each step reads the same first quote,
resumes the same cursor, and dispatches the same stored child memo as
the physical run. A deferred or spent terminal emits no event. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyActualTimeline
open scoped NNReal
open NativeClockMachine (Frame Parent)
open NativeClockPhysical (Path)
open NativeColdPhysical (State)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Terminal Group Loop Window Saved fresh fee)
open NativeColdOrder (Service)
open NativeColdTerminal (descend)
open NativeCutPatches (Visit index)
open NativeCappedOrderedSweep (Ready)
open NativeCappedCutSpans (OrderedPath)
open NativeCappedCutExecution (Valid)
open NativeCappedShape (Shape)
open NativeCappedTemporalLayout (Layout)
open NativeSchedule (Plan lowerCut)
open NativeSoftBodyFrameTimeline (Tape mapped)
open NativeSoftBodyClockTimeline (silent serial Realizes walk)
open NativeSoftBodySweepTimeline (selections Call)
open NativePhysicalCalendar (Addressing)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}

def leaf (loc : Addressing A T full) : {t : MarkTree.Tree ℝ}→Terminal t→Window→Path full t→State A T full h→Tape t
  | _,.quiet _,_,_,_ => silent
  | _,.leaf b,win,path,s =>
    match loc.handle (path.embed (.vertex b)) with
    | none => silent
    | some a =>
      if s.store.machine.finished a then silent else
        match NativeColdObservation.selected win.2 (s.store.machine.key a) with
        | none => silent
        | some z => fun n => [⟨ClosedPhysicalRoot.event loc.ports a z n,.leaf b win.2.hi⟩]

omit [DecidableEq A] [DecidableEq T] in
theorem leaf_real (loc : Addressing A T full) (term : Terminal t) (win : Window) (path : Path full t) (s : State A T full h)
    (bound : (lowerCut win.2.lo).Included win.2.hi) : Realizes t win.2.lo win.2.hi (leaf loc term win path s) := by
  cases term with
  | quiet => exact NativeSoftBodyClockTimeline.none bound
  | leaf b =>
    cases name : loc.handle (path.embed (.vertex b)) with
    | none => simpa only [leaf,name] using NativeSoftBodyClockTimeline.none (g:=.vertex b) bound
    | some a =>
      cases spent : s.store.machine.finished a with
      | true => simpa only [leaf,name,spent,ite_true] using NativeSoftBodyClockTimeline.none (g:=.vertex b) bound
      | false =>
        cases picked : NativeColdObservation.selected win.2 (s.store.machine.key a) with
        | none => simpa only [leaf,name,spent,Bool.false_eq_true,ite_false,picked] using NativeSoftBodyClockTimeline.none (g:=.vertex b) bound
        | some z =>
          let e := ClosedPhysicalRoot.event loc.ports a z 0
          let plan : Plan Unit (.vertex b) win.2.lo win.2.hi :=
            .leaf b bound ⟨fun _ => some e,fun _ _ => ()⟩
          have inside := NativeColdObservation.positioned win.2 _ picked
          exact ⟨plan,fun n => by simp [plan,NativeCutPatches.run,e,ClosedPhysicalRoot.event,inside,leaf,name,spent,picked]⟩

variable (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h)) (loc : Addressing A T full)
variable (family : Site full→GraphRows G point)
local notation "business" => NativeObservedWaitingExecution.visitor slots loc family

def service (gr : Group G pts h (Program G pts h k) t) (path : Path full t) (f : Frame gr.width) :
    Service A T full h gr.count ((i : Fin (gr.count+1)) × Saved k (gr.child i)) :=
  ⟨fun p => ⟨p.index,fresh k (gr.child p.index) p.key⟩,fun _ memo state =>
    let out := NativeCappedKernel.run slots leaders business k (gr.child memo.1) ⟨_,.localCell f⟩
      (descend f (gr.route memo.1) path) memo.2 state
    (out.1,out.2.map (fun next => ⟨memo.1,next⟩))⟩

def liftChild (r : NativeColdTerminal.Route w t u) (f : Frame w) (out : Tape u) : Tape t :=
  mapped (NativeSoftBodyWarmTimeline.lift (NativeCappedPatchedPaths.down f r (NativeCappedPatchedPaths.origin t))) out

def run : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → (win : Window) →
    Path full t → Saved k p → State A T full h → Tape t
  | 0,_,p,win,path,_,s => leaf loc p win path s
  | _+1,_,.inl p,win,path,_,s => leaf loc p win path s
  | k+1,_,.inr gr,win,path,old,s =>
    let latest := NativeCappedProgram.refresh gr.range old.cursor old.first win.2.lo s
    let span := NativeClockMachine.enter gr.width gr.positive gr.reserve win.2 old.cursor (fun _ => some latest.1)
    let serve := service slots leaders loc family gr path
    let emit (f : Frame gr.width) (x : Call A T full h gr.count ((i : Fin (gr.count+1)) × Saved k (gr.child i))) :=
      let i := x.memo.1
      liftChild (gr.route i) f (run k (gr.child i) ⟨_,.localCell f⟩ (descend f (gr.route i) path) x.memo.2 x.before)
    let rows (f : Frame gr.width) (s : Loop A T full h gr.count _) :=
      serial ((selections slots leaders gr f (serve f) s).map (emit f))
    let step (f : Frame gr.width) := NativeCappedProgram.frames slots leaders gr.gaps gr.directory serve [f]
    let start := fee s (1+latest.2+span.tested+span.setup+span.probes)
    walk step rows span.frames ⟨start,old.opened,old.items⟩

private theorem mounted (k : Nat) (p : Program G pts h k t) (name : Site t→Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (win : Window) (path : Path full t)
    (mono : OrderedPath path) (memo : Saved k p) (valid : Valid k p memo) (s : State A T full h) :
    let out := NativeCappedKernel.run slots leaders business k p win path memo s
    NativeCappedCutSpans.Span (NativeCappedCutSpans.Window path win.2.lo win.2.hi) s.samples out.1.samples ∧
    ∀next,out.2=some next→Valid k p next := by
  apply NativeCappedCutExecution.observed slots leaders business _ k p name shape layout win path mono memo valid s
  intro t term w path s
  cases term with
  | quiet => exact NativeCappedCutSpans.idle _ _
  | leaf b => exact NativeCappedCutExecution.terminal slots loc (family (path.embed (.vertex b))) (.leaf b) w path s

theorem realized (k : Nat) (p : Program G pts h k t) (name : Site t→Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (win : Window)
    (bound : (lowerCut win.2.lo).Included win.2.hi) (path : Path full t) (mono : OrderedPath path)
    (memo : Saved k p) (valid : Valid k p memo) (s : State A T full h) :
    Realizes t win.2.lo win.2.hi (run slots leaders loc family k p win path memo s) := by
  induction k generalizing t win s with
  | zero => exact leaf_real loc p win path s bound
  | succ k ih =>
    cases p with
    | inl p => exact leaf_real loc p win path s bound
    | inr gr =>
      let latest := NativeCappedProgram.refresh gr.range memo.cursor memo.first win.2.lo s
      let span := NativeClockMachine.enter gr.width gr.positive gr.reserve win.2 memo.cursor (fun _ => some latest.1)
      let serve := service slots leaders loc family gr path
      let good := fun i (v : (j : Fin (gr.count+1)) × Saved k (gr.child j)) => v.1=i ∧ Valid k (gr.child v.1) v.2
      let emit (f : Frame gr.width) (x : Call A T full h gr.count ((i : Fin (gr.count+1)) × Saved k (gr.child i))) :=
        liftChild (gr.route x.memo.1) f (run slots leaders loc family k (gr.child x.memo.1) ⟨_,.localCell f⟩
          (descend f (gr.route x.memo.1) path) x.memo.2 x.before)
      let rows (f : Frame gr.width) (live : Loop A T full h gr.count _) :=
        serial ((selections slots leaders gr f (serve f) live).map (emit f))
      let step (f : Frame gr.width) := NativeCappedProgram.frames slots leaders gr.gaps gr.directory serve [f]
      let ready := fun (st : Loop A T full h gr.count _) => Ready gr.directory good gr.range.first.val (gr.range.last.val+1) st.items
      let start := fee s (1+latest.2+span.tested+span.setup+span.probes)
      let initial : Loop A T full h gr.count _ := ⟨start,memo.opened,memo.items⟩
      have ord := NativeClockMachine.ordered gr.width gr.positive gr.reserve win.2 memo.cursor (fun _ => some latest.1)
      apply NativeSoftBodyClockTimeline.walk_real step rows ready win.2.lo win.2.hi bound span.frames ord.inside ord.forward _ initial valid
      intro f mem live cache
      have fits := NativeSchedule.openBelow (ord.inside f mem).2.2
      have cold (p : NativeColdPivot.Pivot A h gr.count) : good p.index ((serve f).first p) :=
        ⟨rfl,NativeCappedCutExecution.first k _ p.key⟩
      constructor
      · apply NativeSoftBodyClockTimeline.actual_frame slots leaders gr name shape.1 layout.1 f fits (serve f)
          live good cold cache (emit f)
        intro x ok
        obtain ⟨i,⟨j,m⟩,st⟩ := x
        change j=i ∧ Valid k (gr.child j) m at ok
        obtain ⟨rfl,present⟩ := ok
        obtain ⟨body,written⟩ := ih (gr.child j) _ (shape.2 j) (layout.2 j) ⟨_,.localCell f⟩ fits
          (descend f (gr.route j) path) (NativeCappedCutSpans.ordered_down f (gr.route j) path mono) m present st
        refine ⟨body,?_⟩
        have wrapped := NativeSoftBodyFrameTimeline.routed (gr.route j) f (NativeCappedPatchedPaths.origin t) rfl
          (NativeSoftBodyFrameTimeline.Patch.payload body)
        have plain {v : Tape t} : mapped (NativeSoftBodyWarmTimeline.lift (NativeCappedPatchedPaths.origin t)) v=v := by
          funext n;exact List.map_id _
        rw [plain] at wrapped
        exact wrapped.trans (congrArg (mapped (NativeSoftBodyWarmTimeline.lift _)) (funext written))
      · have warm (i) (v : (j : Fin (gr.count+1)) × Saved k (gr.child j)) (st) (fits : good i v) :
            NativeCappedOrderedSweep.Serves good (NativeCappedCutFrames.During gr path f) (serve f) i v st := by
          obtain ⟨j,m⟩ := v
          obtain ⟨rfl,yes⟩ := fits
          have worked := mounted slots leaders loc family k (gr.child j) _ (shape.2 j) (layout.2 j) ⟨_,.localCell f⟩
            (descend f (gr.route j) path) (NativeCappedCutSpans.ordered_down f (gr.route j) path mono) m yes st
          refine ⟨worked.1,?_⟩
          intro next eq
          obtain ⟨v,saved,rfl⟩ := Option.map_eq_some_iff.mp eq
          exact ⟨rfl,worked.2 _ saved⟩
        have single : NativeClockMachine.Ordered win.2 [f] := ⟨by intro x hx;obtain rfl := List.mem_singleton.mp hx;exact ord.inside _ mem,by simp⟩
        exact (NativeCappedCutFrames.frames slots leaders gr name shape.1 layout.1 path mono win.2 [f] single good serve
          (by intro a ha;obtain rfl := List.mem_singleton.mp ha;intro p st;exact warm _ _ _ (cold p))
          (by intro a ha;obtain rfl := List.mem_singleton.mp ha;exact warm) live cache).2

/-- A fresh physical job starts with the actual one-range cold memo.
Its tape admits a single typed plan for every possible starting serial. -/
theorem begin (k : Nat) (p : Program G pts h k full) (name : Site full→Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name)
    (lo : ℝ) (hi : NativeCuts.Cut ℝ) (bound : (lowerCut lo).Included hi) (s : State A T full h) :
    Realizes full lo hi (run slots leaders loc family k p ⟨none,.root lo hi⟩ ⟨id,id⟩ (fresh k p lo) s) :=
  realized slots leaders loc family k p name shape layout ⟨none,.root lo hi⟩ bound ⟨id,id⟩
    NativeCappedCutSpans.root_path (fresh k p lo) (NativeCappedCutExecution.first k p lo) s

end UndirectedSSSP.NativeSoftBodyActualTimeline
