import NativeCappedKernel
import NativeCappedCutFrames

/-! The genuine capped interpreter preserves physical cut chronology at
every ticket site, through cold launches, recursive resumptions, skipped
terminals and the inclusive final frame. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativeCappedCutExecution
open scoped NNReal
open NativeColdProgram (Program Group Terminal Saved fee fresh)
open NativeCappedOrderedSweep (Ready)
open NativeCappedCutSpans (Span Window OrderedPath)
open NativeCappedShape (Shape)
open NativeCappedTemporalLayout (Layout)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeClockPhysical (Path)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open NativeSchedule (Reading Positioned lowerCut)
open NativeCuts (Cut)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}

def Valid : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → Saved k p→Prop
  | 0,_,_,_ => True
  | _+1,_,.inl _,_ => True
  | k+1,_,.inr g,mem => Ready g.directory
      (fun i (v : (a : Fin (g.count+1)) × Saved k (g.child a)) => v.1=i ∧ Valid k (g.child v.1) v.2)
      g.range.first.val (g.range.last.val+1) mem.items

theorem first (k : Nat) {t} (p : Program G pts h k t) (z : ℝ) : Valid k p (fresh k p z) := by
  cases k with
  | zero => trivial
  | succ n => cases p with
    | inl p => trivial
    | inr g => exact NativeCappedOrderedSweep.cold _ _ _

variable [DecidableEq A] [DecidableEq T] (slots : Handles A h) (leaders : Array (Index h))
variable (loc : Addressing A T full) (rows : GraphRows G point)

theorem terminal (p : Terminal t) (win : NativeColdProgram.Window) (path : Path full t) (s : State A T full h) :
    Span (Window path win.2.lo win.2.hi) s.samples (NativeCappedProgram.terminal slots loc rows p win path s).1.samples := by
  cases p with
  | quiet => exact NativeCappedCutSpans.idle _ _
  | leaf b =>
    let body := fee s 1
    simp only [NativeCappedProgram.terminal,NativeColdObservation.visit]
    cases named : loc.handle (path.embed (.vertex b)) with
    | none => exact NativeCappedCutSpans.idle _ _
    | some a =>
      dsimp only
      cases spent : body.store.machine.finished a with
      | true => exact NativeCappedCutSpans.idle _ _
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        cases picked : NativeColdObservation.selected win.2 (body.store.machine.key a) with
        | none => exact NativeCappedCutSpans.idle _ _
        | some z =>
          let fire := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
          let read : Reading (.vertex b) := ⟨fire,.vertex b,fun _ => win.2.hi⟩
          have inside := NativeColdObservation.positioned win.2 _ picked
          have bounds := NativeSchedule.openBelow (win.2.hi.downward inside.1 inside.2)
          have valid : Positioned win.2.lo win.2.hi read := by
            refine ⟨inside,lowerCut win.2.lo,win.2.hi,.leaf b bounds,Cut.inc_refl _,Cut.inc_refl _,?_,inside.2,rfl⟩
            intro a;cases a;rfl
          exact NativeCappedCutSpans.one _ ⟨read,valid,rfl⟩

omit [DecidableEq T] in
theorem observed (business : NativeCappedKernel.Visitor A T full h)
    (atLeaf : ∀{t} (p : Terminal t) (win : NativeColdProgram.Window) (path : Path full t) (s : State A T full h),
      Span (Window path win.2.lo win.2.hi) s.samples (NativeCappedKernel.terminal business p win path s).1.samples)
    (k : Nat) {t} (p : Program G pts h k t) (name : Site t→Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name)
    (win : NativeColdProgram.Window) (path : Path full t) (mono : OrderedPath path)
    (mem : Saved k p) (ok : Valid k p mem) (s : State A T full h) :
    let out := NativeCappedKernel.run slots leaders business k p win path mem s
    Span (Window path win.2.lo win.2.hi) s.samples out.1.samples ∧ ∀cache,out.2=some cache→Valid k p cache := by
  induction k generalizing t win s with
  | zero => exact ⟨atLeaf p win path s,fun _ _ => trivial⟩
  | succ k ih =>
    cases p with
    | inl p => exact ⟨atLeaf p win path s,fun _ _ => trivial⟩
    | inr g =>
      let latest := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
      have order := NativeClockMachine.ordered g.width g.positive g.reserve win.2 mem.cursor (fun _ => some latest.1)
      let good := fun i (v : (a : Fin (g.count+1)) × Saved k (g.child a)) => v.1=i ∧ Valid k (g.child v.1) v.2
      let dispatch : (f : NativeClockMachine.Frame g.width) → NativeColdOrder.Service A T full h g.count ((i : Fin (g.count+1)) × Saved k (g.child i)) :=
        fun f => ⟨fun p => ⟨p.index,fresh k (g.child p.index) p.key⟩,fun _ v live =>
          let result := NativeCappedKernel.run slots leaders business k (g.child v.1) ⟨_,.localCell f⟩
            (NativeColdTerminal.descend f (g.route v.1) path) v.2 live
          (result.1,result.2.map (fun a => ⟨v.1,a⟩))⟩
      have warm (f) (i) (v : (a : Fin (g.count+1)) × Saved k (g.child a)) (live) (fits : good i v) :
          NativeCappedOrderedSweep.Serves good (NativeCappedCutFrames.During g path f) (dispatch f) i v live := by
        rcases v with ⟨j,v⟩
        obtain ⟨rfl,stored⟩ := fits
        have done_ := ih (g.child j) _ (shape.2 j) (layout.2 j) ⟨_,.localCell f⟩
          (NativeColdTerminal.descend f (g.route j) path) (NativeCappedCutSpans.ordered_down f (g.route j) path mono) v stored live
        refine ⟨done_.1,?_⟩
        intro saved eq
        obtain ⟨value,present,rfl⟩ := Option.map_eq_some_iff.mp eq
        exact ⟨rfl,done_.2 _ present⟩
      let start := fee s (1+latest.2+visit.tested+visit.setup+visit.probes)
      have all := NativeCappedCutFrames.frames slots leaders g name shape.1 layout.1 path mono win.2 visit.frames order good dispatch
        (fun f _ p live => warm f p.index ((dispatch f).first p) live ⟨rfl,first k _ p.key⟩)
        (fun f _ i v live => warm f i v live) ⟨start,mem.opened,mem.items⟩ ok
      refine ⟨NativeCappedCutSpans.map all.1 ?_,?_⟩
      · rintro x ⟨f,hf,within⟩
        exact NativeCappedCutSpans.widen path (order.inside f hf).1 (order.inside f hf).2.1 x within
      · intro cache saved
        simp only [NativeCappedKernel.run] at saved
        split at saved
        · obtain rfl := Option.some.inj saved;exact all.2
        · contradiction

theorem run (k : Nat) {t} (p : Program G pts h k t) (name : Site t→Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name)
    (win : NativeColdProgram.Window) (path : Path full t) (mono : OrderedPath path)
    (mem : Saved k p) (ok : Valid k p mem) (s : State A T full h) :
    let out := NativeCappedProgram.run slots leaders loc rows k p win path mem s
    Span (Window path win.2.lo win.2.hi) s.samples out.1.samples ∧ ∀cache,out.2=some cache→Valid k p cache := by
  rw [←NativeCappedKernel.physical slots leaders loc rows k p win path mem s]
  apply observed slots leaders (NativeCappedKernel.callback slots loc rows) _ k p name shape layout win path mono mem ok s
  intro t p w path s
  cases p with
  | quiet => exact NativeCappedCutSpans.idle _ _
  | leaf b => exact terminal slots loc rows (.leaf b) w path s

theorem begun (k : Nat) (p : Program G pts h k full) (shape : Shape slots leaders k p loc.handle)
    (layout : Layout slots k p loc.handle) (lo : ℝ) (hi : Cut ℝ) (s : State A T full h) :
    Span (Window ⟨id,id⟩ lo hi) s.samples (NativeCappedProgram.begin slots leaders loc rows p lo hi s).1.samples :=
  (run slots leaders loc rows k p loc.handle shape layout ⟨none,.root lo hi⟩ ⟨id,id⟩
    NativeCappedCutSpans.root_path (fresh k p lo) (first k p lo) s).1

end UndirectedSSSP.NativeCappedCutExecution
