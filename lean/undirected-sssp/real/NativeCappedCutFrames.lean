import NativeCappedOrderedSweep
import NativeCappedShape

/-! Across capped frames, chronological service of child subtrees yields
increasing tagged cuts at every physical site of the overall clock. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedCutFrames
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeCappedOrderedSweep (Ready Serves)
open NativeCappedCutSpans (Span Window Before OrderedPath)
open NativeColdProgram (Program Group Loop fee Saved)
open NativeColdPhysical (State)
open NativeColdOrder (Item Acc Service)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeClockMachine (Frame Parent Ordered)
open NativeClockPhysical (Path)
open NativeColdTerminal (descend)
open NativePhysicalCalendar (Sample)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))

theorem ordinal (g : Group G pts h (Program G pts h k) t) (name : Site t→Option A)
    (roster : NativeCappedShape.Roster slots leaders g name) (i j : Fin (g.count+1))
    (after_ : NativeCappedFenceSweep.Following (g.directory.bounds.get i) (g.directory.bounds.get j)) : i.val<j.val := by
  unfold NativeCappedFenceSweep.Following at after_
  rw [roster.places.indexed,roster.places.indexed] at after_
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact lt
  · obtain rfl := Fin.ext eq;exact (not_lt_of_ge (roster.bands.row i).ordered after_).elim
  · have earlier := roster.bands.separated gt
    have left := (roster.bands.row i).ordered
    have right := (roster.bands.row j).ordered
    omega

def During (g : Group G pts h (Program G pts h k) t) (path : Path full t) (f : Frame g.width) (i : Fin (g.count+1)) (x : Sample A T full) :=
  Window (descend f (g.route i) path) f.slice.lower f.slice.rightCut x

def Frames (path : Path full t) (fs : List (Frame w)) (x : Sample A T full) :=
  ∃f∈fs,Window path f.slice.lower f.slice.rightCut x

variable [DecidableEq A]
theorem frames (g : Group G pts h (Program G pts h k) t) (name : Site t→Option A)
    (roster : NativeCappedShape.Roster slots leaders g name) (layout : NativeCappedTemporalLayout.GroupData slots g name)
    (path : Path full t) (mono : OrderedPath path) (win : Parent tag) (fs : List (Frame g.width)) (order : Ordered win fs)
    (good : Fin (g.count+1)→M→Prop) (serve : (f : Frame g.width)→Service A T full h g.count M)
    (fresh : ∀f∈fs,∀(p : NativeColdPivot.Pivot A h g.count) s,Serves good (During g path f) (serve f) p.index ((serve f).first p) s)
    (warm : ∀f∈fs,∀i v s,good i v→Serves good (During g path f) (serve f) i v s)
    (s : Loop A T full h g.count M) (ready : Ready g.directory good g.range.first.val (g.range.last.val+1) s.items) :
    let out := NativeCappedProgram.frames slots leaders g.gaps g.directory serve fs s
    Span (Frames path fs) s.physical.samples out.physical.samples ∧ Ready g.directory good g.range.first.val (g.range.last.val+1) out.items := by
  induction fs generalizing s with
  | nil => exact ⟨NativeCappedCutSpans.idle _ _,ready⟩
  | cons f fs ih =>
    let d := g.directory
    let op := NativeColdForce.step (T:=T) (g:=full) slots leaders g.gaps d f
    let seed : Acc A T full h g.count M := ⟨s.physical,s.opened,[],0,0,0,0⟩
    let actual := NativeCappedSweep.sweep op d (serve f) s.items seed
    have child := NativeCappedOrderedSweep.sweep d good (During g path f)
      (fun i j apart x y hx hy => NativeCappedCutSpans.spatial f (g.route i) (g.route j) path mono
        (NativeCappedRouteOrder.physical slots g name layout i j (ordinal slots leaders g name roster i j apart))
        (NativeSchedule.openBelow (order.inside f List.mem_cons_self).2.2) hx hy) op (serve f)
      (fun r tags st p chosen => NativeColdForce.position slots leaders g.gaps d f r tags st chosen)
      (NativeCappedPositions.unchanged slots leaders g.gaps d f) (fresh f List.mem_cons_self)
      (warm f List.mem_cons_self) s.items g.range.first.val (g.range.last.val+1)
      (g.range.ordered.trans (Nat.le_succ _)) ready seed
    obtain ⟨items,records,all⟩ := child.items
    have equal : actual.reverse.reverse=items := by
      change actual.reverse=items.reverse++[] at records
      simp [records]
    let next : Loop A T full h g.count M := ⟨fee actual.state (1+s.items.length+actual.served+actual.reverse.reverse.length),
      actual.opened,actual.reverse.reverse⟩
    have nextReady : Ready d good g.range.first.val (g.range.last.val+1) next.items := by
      change Ready d good _ _ actual.reverse.reverse
      rw [equal];exact all
    have later : Ordered win fs := ⟨fun q hq => order.inside q (List.mem_cons_of_mem _ hq),(List.pairwise_cons.mp order.forward).2⟩
    obtain ⟨tail,final_⟩ := ih later (fun q hq => fresh q (List.mem_cons_of_mem _ hq)) (fun q hq => warm q (List.mem_cons_of_mem _ hq)) next nextReady
    have first : Span (Window path f.slice.lower f.slice.rightCut) s.physical.samples next.physical.samples :=
      NativeCappedCutSpans.map child.log (by rintro x ⟨i,_,hit⟩;exact NativeCappedCutSpans.parent f (g.route i) path hit)
    refine ⟨NativeCappedCutSpans.join first tail ?_ ?_ ?_,final_⟩
    · exact fun x hx => ⟨f,List.mem_cons_self,hx⟩
    · rintro x ⟨q,hq,hit⟩;exact ⟨q,List.mem_cons_of_mem _ hq,hit⟩
    · rintro x y hx ⟨j,hj,hy⟩
      exact NativeCappedCutSpans.time path mono ((List.pairwise_cons.mp order.forward).1 j hj) hx hy

end UndirectedSSSP.NativeCappedCutFrames
