import NativeSoftBodyActualTimeline
import NativeCappedKeyDrops

/-! Link the typed trace to the actual newest-first physical receipts,
including the counter used by the next leaf and the complete inherited
cut function at every ticket. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyTimelineReceipts
open NativeSoftBodyFrameTimeline (Tape concat mapped)
open NativeSoftBodyClockTimeline (silent serial walk)
open NativeSoftBodySweepTimeline (Call selections)
open NativeClockMachine (Frame)
open NativeClockPhysical (Path)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory)
open NativeColdOrder (Acc Item Service hot)
open NativeCappedSweep (Step)
open NativeColdProgram (Program Group Terminal Window Saved Loop fee)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing Sample)
open NativeCutPatches (Visit)
open NativeSchedule (Reading)
open MarkTree (Site)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def stamp (s : State A T full h) := (s.store.machine.body.next,s.samples.map Sample.reading)
def Writes (read : Visit g→B) (t : Tape g) (a b : Nat×List B) : Prop :=
  b.1=a.1+(t a.1).length ∧ b.2=((t a.1).map read).reverse ++ a.2

theorem idle (read : Visit g→B) (a : Nat×List B) : Writes read silent a a := by simp [Writes,silent]

theorem join (read : Visit g→B) {x y : Tape g} {a b c : Nat×List B}
    (first : Writes read x a b) (last : Writes read y b c) : Writes read (concat x y) a c := by
  obtain ⟨clock,local_⟩ := first
  obtain ⟨next,all⟩ := last
  simp only [Writes,concat,List.length_append,List.map_append,List.reverse_append,←clock]
  exact ⟨by omega,by rw [all,local_,List.append_assoc]⟩

private theorem assoc (x y z : Tape g) : concat (concat x y) z=concat x (concat y z) := by
  funext s;simp [concat,Nat.add_assoc,List.append_assoc]

private theorem serial_append (fs gs : List (Tape g)) : serial (fs++gs)=concat (serial fs) (serial gs) := by
  induction fs with
  | nil => funext s;simp [serial,concat,silent]
  | cons f fs ih => exact (congrArg (concat f) ih).trans (assoc ..).symm

variable {A T M : Type} {full t : MarkTree.Tree ℝ}
variable (step : Step A T full h m) (d : Directory h m) (service : Service A T full h m M)
variable (read : Visit t→Reading full) (emit : Call A T full h m M→Tape t)
variable (untouched : ∀r tags s,stamp (step r tags s).physical=stamp s)
variable (child : ∀i v s,Writes read (emit ⟨i,v,s⟩) (stamp s) (stamp (service.visit i v s).1))
include untouched child

theorem scan (fuel : Nat) (r : Range h) (a : Acc A T full h m M) :
    Writes read (serial ((NativeSoftBodySweepTimeline.scan step d service fuel r a).map emit))
      (stamp a.state) (stamp (NativeCappedSweep.scan step d service fuel r a).state) := by
  induction fuel generalizing r a with
  | zero => exact idle ..
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases selected : out.pivot with
    | none =>
      simp only [NativeSoftBodySweepTimeline.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=none from selected,List.map_nil,serial]
      rw [untouched];exact idle ..
    | some p =>
      let rect := d.bounds.get p.index
      let launch := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let left := if prior : r.first.val<rect.first.val then NativeCappedSweep.scan step d service fuel (NativeColdIntervals.left r rect prior) launch else launch
      let first := if prior : r.first.val<rect.first.val then NativeSoftBodySweepTimeline.scan step d service fuel (NativeColdIntervals.left r rect prior) launch else []
      let here : Call A T full h m M := ⟨p.index,service.first p,left.state⟩
      let next := hot service p.index (service.first p) left
      let final_ := if past : rect.last.val<r.last.val then NativeCappedSweep.scan step d service fuel (NativeColdIntervals.right r rect past) next else next
      let last := if past : rect.last.val<r.last.val then NativeSoftBodySweepTimeline.scan step d service fuel (NativeColdIntervals.right r rect past) next else []
      have before : Writes read (serial (first.map emit)) (stamp a.state) (stamp left.state) := by
        rw [←untouched r a.opened a.state]
        dsimp only [first,left];split
        · rename_i prior;exact ih (NativeColdIntervals.left r rect prior) launch
        · exact idle ..
      have center : Writes read (emit here) (stamp left.state) (stamp next.state) := child ..
      have after : Writes read (serial (last.map emit)) (stamp next.state) (stamp final_.state) := by
        dsimp only [last,final_];split
        · rename_i past;exact ih (NativeColdIntervals.right r rect past) next
        · exact idle ..
      simp only [NativeSoftBodySweepTimeline.scan,NativeCappedSweep.scan,show (step r a.opened a.state).pivot=some p from selected]
      change Writes read (serial ((first++here::last).map emit)) _ (stamp final_.state)
      rw [List.map_append,serial_append]
      exact join _ before (join _ center after)

theorem sweep (xs : List (Item M h m)) (a : Acc A T full h m M) :
    Writes read (serial ((NativeSoftBodySweepTimeline.sweep step d service xs a).map emit))
      (stamp a.state) (stamp (NativeCappedSweep.sweep step d service xs a).state) := by
  induction xs generalizing a with
  | nil => exact idle ..
  | cons x xs ih =>
    cases x with
    | hot i v => exact join _ (child i v a.state) (ih (hot service i v a))
    | cold r =>
      simp only [NativeSoftBodySweepTimeline.sweep,List.map_append,serial_append,NativeCappedSweep.sweep]
      exact join _ (scan step d service read emit untouched child _ r a) (ih _)

omit untouched child
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h)) (loc : Addressing A T full)
variable (family : Site full→GraphRows G point)
local notation "business" => NativeObservedWaitingExecution.visitor slots loc family

def reading (p : Path full t) (v : Visit t) := NativeCappedPositions.lift p v.reading

private theorem delivered (s : NativeColdOffers.Store A B h) (offers : List (WindowExhaustion.Offer A)) :
    (offers.foldl (NativeColdOffers.deliver slots) s).machine.body=s.machine.body := by
  induction offers generalizing s with
  | nil => rfl
  | cons a os ih =>
    rw [List.foldl_cons,ih,NativeColdOffers.machine];rfl

theorem terminal (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) :
    Writes (reading path) (NativeSoftBodyActualTimeline.leaf loc p win path s) (stamp s)
      (stamp (NativeCappedKernel.terminal business p win path s).1) := by
  cases p with
  | quiet => exact idle ..
  | leaf b =>
    let paid := fee s 1
    change Writes _ (NativeSoftBodyActualTimeline.leaf loc (.leaf b) win path s) _
      (stamp (NativeColdObservation.visit slots loc (family (path.embed (.vertex b))) _ win.2 (path.lift _) paid).1)
    cases id : loc.handle (path.embed (.vertex b)) with
    | none =>
      simp only [NativeSoftBodyActualTimeline.leaf,NativeColdObservation.visit,id]
      exact idle ..
    | some a =>
      cases spent : s.store.machine.finished a with
      | true =>
        simp only [NativeSoftBodyActualTimeline.leaf,NativeColdObservation.visit,id,show paid.store.machine.finished a=true from spent,spent,ite_true]
        exact idle ..
      | false =>
        cases selected : NativeColdObservation.selected win.2 (s.store.machine.key a) with
        | none =>
          simp only [NativeSoftBodyActualTimeline.leaf,NativeColdObservation.visit,id,show paid.store.machine.finished a=false from spent,spent,Bool.false_eq_true,ite_false,show NativeColdObservation.selected win.2 (paid.store.machine.key a)=none from selected,selected]
          exact idle ..
        | some z =>
          simp only [NativeSoftBodyActualTimeline.leaf,NativeColdObservation.visit,id,show paid.store.machine.finished a=false from spent,spent,Bool.false_eq_true,ite_false,show NativeColdObservation.selected win.2 (paid.store.machine.key a)=some z from selected,selected]
          constructor
          · change ClosedPhysicalRoot.Book.next (A:=A) (T:=T) ((List.foldl (NativeColdOffers.deliver slots) _ _).machine.body)=_
            rw [delivered];rfl
          · rfl

theorem lifted (r : NativeColdTerminal.Route w t u) (f : Frame w) (p : Path full t) (v : Visit u) :
    reading p (NativeSoftBodyWarmTimeline.lift (NativeCappedPatchedPaths.down f r (NativeCappedPatchedPaths.origin t)) v)=
    reading (NativeColdTerminal.descend f r p) v := by
  let old := NativeCappedPatchedPaths.down f r (NativeCappedPatchedPaths.origin t)
  let base : Path t t := ⟨id,id⟩
  have origin : old.native=NativeColdTerminal.descend f r base := NativeCappedPatchedPaths.down_exact f r _
  have site : (old.frame.wrap v.path).site=NativeCappedShape.embed r v.path.site := (old.frame.site_exact v.path).trans
    ((congrFun (congrArg Path.embed origin) v.path.site).trans (NativeCappedShape.embedded f r base v.path.site))
  have cut : (old.frame.wrap v.path).cuts=NativeCappedRouteCuts.lift f r v.path.cuts := (old.frame.cuts_exact v.path).trans
    ((congrFun (congrArg Path.lift origin) v.path.cuts).trans (NativeCappedRouteCuts.lifted f r base v.path.cuts))
  change (⟨v.event,p.embed (old.frame.wrap v.path).site,p.lift (old.frame.wrap v.path).cuts⟩ : Reading full)=
    ⟨v.event,(NativeColdTerminal.descend f r p).embed v.path.site,(NativeColdTerminal.descend f r p).lift v.path.cuts⟩
  rw [site,cut,NativeCappedShape.embedded,NativeCappedRouteCuts.lifted]

private theorem routed {r : NativeColdTerminal.Route w t u} {f : Frame w} {p : Path full t}
    {tr : Tape u} {a b : Nat×List (Reading full)}
    (old : Writes (reading (NativeColdTerminal.descend f r p)) tr a b) :
    Writes (reading p) (NativeSoftBodyActualTimeline.liftChild r f tr) a b := by
  obtain ⟨count,log⟩ := old
  refine ⟨by simpa [NativeSoftBodyActualTimeline.liftChild,mapped] using count,?_⟩
  change b.2=(((tr a.1).map _).map (reading p)).reverse++a.2
  rw [List.map_map,show (reading p ∘ NativeSoftBodyWarmTimeline.lift (NativeCappedPatchedPaths.down f r (NativeCappedPatchedPaths.origin t)))=reading (NativeColdTerminal.descend f r p) from funext (lifted r f p)]
  exact log

theorem run (k : Nat) (p : Program G pts h k t) (win : Window) (path : Path full t)
    (memo : Saved k p) (s : State A T full h) :
    Writes (reading path) (NativeSoftBodyActualTimeline.run slots leaders loc family k p win path memo s)
      (stamp s) (stamp (NativeCappedKernel.run slots leaders business k p win path memo s).1) := by
  induction k generalizing t win s with
  | zero => exact terminal slots loc family p win path s
  | succ k ih =>
    cases p with
    | inl p => exact terminal slots loc family p win path s
    | inr gr =>
      let latest := NativeCappedProgram.refresh gr.range memo.cursor memo.first win.2.lo s
      let span := NativeClockMachine.enter gr.width gr.positive gr.reserve win.2 memo.cursor (fun _ => some latest.1)
      let serve := NativeSoftBodyActualTimeline.service slots leaders loc family gr path
      let emit (f : Frame gr.width) (x : Call A T full h gr.count ((i : Fin (gr.count+1)) × Saved k (gr.child i))) :=
        NativeSoftBodyActualTimeline.liftChild (gr.route x.memo.1) f (NativeSoftBodyActualTimeline.run slots leaders loc family
          k (gr.child x.memo.1) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (gr.route x.memo.1) path) x.memo.2 x.before)
      let rows (f : Frame gr.width) (live : Loop A T full h gr.count _) := serial ((selections slots leaders gr f (serve f) live).map (emit f))
      let step (f : Frame gr.width) := NativeCappedProgram.frames slots leaders gr.gaps gr.directory serve [f]
      let start := fee s (1+latest.2+span.tested+span.setup+span.probes)
      let initial : Loop A T full h gr.count _ := ⟨start,memo.opened,memo.items⟩
      have one (f : Frame gr.width) (v : Loop A T full h gr.count _) :
          Writes (reading path) (rows f v) (stamp v.physical) (stamp (step f v).physical) := by
        let pivot := NativeColdForce.step (T:=T) (g:=full) slots leaders gr.gaps gr.directory f
        have noEvent (r tags s) : stamp (pivot r tags s).physical=stamp s := by
          have law := NativeCappedKeyDrops.step slots gr.gaps gr.directory f leaders r tags s
          exact Prod.ext (congrArg ClosedPhysicalRoot.Book.next law.book) (congrArg (List.map Sample.reading) law.samples)
        apply sweep pivot gr.directory (serve f) (reading path) (emit f) noEvent _ v.items
          ⟨v.physical,v.opened,[],0,0,0,0⟩
        intro i val st
        exact routed (ih (gr.child val.1) ⟨_,.localCell f⟩ (NativeColdTerminal.descend f (gr.route val.1) path) val.2 st)
      have frames (fs : List (Frame gr.width)) (v : Loop A T full h gr.count _) :
          Writes (reading path) (walk step rows fs v) (stamp v.physical)
          (stamp (NativeCappedProgram.frames slots leaders gr.gaps gr.directory serve fs v).physical) := by
        induction fs generalizing v with
        | nil => exact idle ..
        | cons f fs ih => exact join _ (one f v) (ih (step f v))
      exact frames span.frames initial

end UndirectedSSSP.NativeSoftBodyTimelineReceipts
