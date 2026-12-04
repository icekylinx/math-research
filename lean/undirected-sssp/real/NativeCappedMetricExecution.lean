import NativeCappedMetricLaunch
import NativeCappedFenceExecution
import NativeCappedEvents

/-! All actual split offers, delayed openings, saved permanent caps and
physical emissions preserve the shifted-distance lower bounds on the
archive and every raw key. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeCappedMetricExecution

open scoped NNReal
open NativeColdProgram (Program Group Terminal Saved Window fee fresh)
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeColdIntervals (Range)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (Layout)
open NativeCappedMetricProgram (Licensed)
open NativeCappedMetricCache (data Cover Seed)
open NativeCappedFenceCache (nested)
open NativeCappedFenceSweep (Bank Protect)
open NativeCappedProgramRanges (Matches)
open NativeCappedChildService (dispatch)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open MarkTree (Site)
open OriginalOutput (Graph IsDistance)
open RoleBaselines (Model)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {h : Nat} {full : MarkTree.Tree ℝ} {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T → V} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows G point)
variable (prices : Model V) (src : V)
local notation "price" => pts.time prices.distance
local notation "P" => fun (s : State A T full h) => NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical s)

structure Calibration : Prop where
  metric : ∀v,IsDistance G src v (prices.distance v)
  typed : ∀b∈rows.batches,∀r∈b.rows,prices.Typed r
  registered : NativePrices.Registered loc.ports rows
  named : NativeCappedSplits.Named (pts:=pts) slots loc prices
  site : ∀x a,loc.handle x=some a → prices.baseline (loc.ports.template a).address=price a

variable (ok : Calibration (pts:=pts) slots loc rows prices src)
local notation "visitor" => NativeCappedKernel.callback slots loc rows

include ok in
private theorem terminal (p : Terminal t) (name : Site t → Option A) (win : Window) (path : Path full t)
    (links : ∀x,loc.handle (path.embed x)=name x) (s : State A T full h) {mask} (bank : Bank slots s mask)
    (cover : Cover (price) name win.2.cap) (old : P s) :
    P (NativeCappedKernel.terminal (visitor) p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf b =>
    apply NativeCappedEvents.priced slots loc rows src prices ok.metric ok.typed ok.registered _ win.2 _ (fee s 1) bank.1 bank.2 old
    intro a at_;rw [ok.site _ _ at_];exact cover a ⟨.vertex b,(links _).symm.trans at_⟩

def Answer (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (zone : Range h) (mask : Index h → Prop)
    (out : State A T full h × Option (Saved k p)) :=
  P out.1 ∧ ∃next,Bank slots out.1 next ∧ Protect zone.first.val (zone.last.val+1) mask next ∧
    ∀mem,out.2=some mem → (data (price) k p name mem).Current zone next

variable (family : Site full → PhysicalBusiness.GraphRows G point) (batches : ∀x,(family x).batches=rows.batches)
def observed : NativeCappedKernel.Visitor A T full h := fun x => NativeCappedKernel.callback slots loc (family x) x

include ok batches in
private theorem observed_terminal (p : Terminal t) (name : Site t → Option A) (win : Window) (path : Path full t)
    (links : ∀x,loc.handle (path.embed x)=name x) (s : State A T full h) {mask} (bank : Bank slots s mask)
    (cover : Cover (price) name win.2.cap) (old : P s) :
    P (NativeCappedKernel.terminal (observed slots loc family) p win path s).1 := by
  cases p with
  | quiet => exact old
  | leaf b =>
    let x := path.embed (.vertex b)
    have ck : Calibration (pts:=pts) slots loc (family x) prices src := by
      refine ⟨ok.metric,?_,?_,ok.named,ok.site⟩
      · intro a present;exact ok.typed a (batches x ▸ present)
      · intro a present;exact ok.registered a (batches x ▸ present)
    exact terminal slots loc (family x) prices src ck (.leaf b) name win path links s bank cover old

include ok batches in
theorem observed_run (k : Nat) {t} (p : Program G pts h k t) (zone : Range h) (name : Site t → Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (road : Licensed k p name) (fits : Matches k p zone)
    (win : Window) (path : Path full t) (links : ∀x,loc.handle (path.embed x)=name x)
    (mem : Saved k p) (s : State A T full h) (mask : Index h → Prop) (bank : Bank slots s mask)
    (cache : (data (price) k p name mem).Current zone mask) (cover : Cover (price) name win.2.cap) (old : P s) :
    Answer (point:=point) slots loc prices src k p name zone mask (NativeCappedKernel.run slots leaders (observed slots loc family) k p win path mem s) := by
  induction k generalizing t zone win s mask with
  | zero =>
    exact ⟨observed_terminal slots loc rows prices src ok family batches p name win path links s bank cover old,mask,
      NativeCappedFenceExecution.terminal slots _ (fun x => NativeCappedFenceExecution.physical slots loc (family x) x) p win path s bank,
      fun _ _ live => live,fun _ _ => ⟨trivial,by simp [data]⟩⟩
  | succ k ih =>
    cases p with
    | inl p =>
      exact ⟨observed_terminal slots loc rows prices src ok family batches p name win path links s bank cover old,mask,
        NativeCappedFenceExecution.terminal slots _ (fun x => NativeCappedFenceExecution.physical slots loc (family x) x) p win path s bank,
        fun _ _ live => live,fun _ _ => ⟨trivial,by simp [data]⟩⟩
    | inr g =>
      obtain ⟨rfl,matching⟩ := fits
      let q := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some q.1)
      let serve := dispatch slots leaders g (observed slots loc family) path
      let need := nested g (fun i => data (price) k (g.child i) (name ∘ embed (g.route i)))
      let home := fun i => Own (name ∘ embed (g.route i))
      let seed := NativeCappedMetricPivot.Seed (h:=h) (pts:=pts) home prices
      let start := fee s (1+q.2+visit.tested+visit.setup+visit.probes)
      let initial : NativeColdProgram.Loop A T full h g.count (NativeCappedChildService.Memo g) := ⟨start,mem.opened,mem.items⟩
      let finish := NativeCappedProgram.frames slots leaders g.gaps g.directory serve visit.frames initial
      have lower : NativeCappedReach.Lower slots pts prices.distance s := fun r a named => (ok.named r a named) ▸ old.2 a
      have inside := NativeCappedMetricLaunch.entered slots leaders g name shape.1 layout.1 src prices.distance ok.metric road.1
        win.2 mem s mask bank cache lower cover
      have laws (f : Frame g.width) (present : f∈visit.frames) : NativeCappedLicensedFrames.Local slots leaders g.gaps g.directory need g.range P seed f (serve f) := by
        have parent := inside.1 f present
        have visit_ (i : Fin (g.count+1)) (piece : Saved k (g.child i)) (state : State A T full h) (mask : Index h → Prop)
            (bank : Bank slots state mask) (live : (data (price) k (g.child i) (name ∘ embed (g.route i)) piece).Current (g.directory.bounds.get i) mask)
            (prior : P state) :
            NativeCappedFenceSweep.Visit slots g.directory need (serve f) i ⟨i,piece⟩ state mask ∧ P ((serve f).visit i ⟨i,piece⟩ state).1 := by
          let command : Window := ⟨_,.localCell f⟩
          let next := NativeColdTerminal.descend f (g.route i) path
          let result := NativeCappedKernel.run slots leaders (observed slots loc family) k (g.child i) command next piece state
          obtain ⟨paid,new_,well,stable,fences⟩ := ih (g.child i) (g.directory.bounds.get i) (name ∘ embed (g.route i)) (shape.2 i) (layout.2 i)
            (road.2.2 i) (matching i) command next (fun x => by rw [NativeCappedShape.embedded,links];rfl) piece state mask bank live
            (fun a ⟨x,there⟩ => parent a ⟨embed (g.route i) x,there⟩) prior
          refine ⟨⟨new_,well,stable,?_⟩,paid⟩
          intro cache ret
          change result.2.map (fun part => (⟨i,part⟩ : NativeCappedFenceCache.Memo g))=some cache at ret
          obtain ⟨part,found,rfl⟩ := Option.map_eq_some_iff.mp ret
          exact (NativeCappedMetricCache.child ..).mpr ⟨rfl,fences part found⟩
        constructor
        · constructor
          · intro r contained bits state cm valid idle paid
            apply NativeCappedMetricPivot.issued slots leaders g.gaps g.directory shape.1.bands shape.1.places home loc prices src
              layout.1.directory layout.1.owned ok.named ok.metric road.2.1 _ f r bits state valid.1 valid.2 idle contained _ paid
            · intro i;obtain ⟨x,_,named⟩ := (layout.1.owned i _).mp (layout.1.anchor i)
              exact ok.named x _ named
            · rintro i a ⟨x,real⟩;exact parent a ⟨embed (g.route i) x,real⟩
          · intro chosen licensed state cm good idle paid
            exact visit_ chosen.index _ state cm good (NativeCappedMetricCache.first (price) k _ _ _ chosen.key
              ⟨chosen.handle,licensed.1,licensed.2⟩ (matching chosen.index) idle) paid
        · rintro i ⟨j,part⟩ state cm good live paid
          obtain ⟨rfl,well⟩ := (NativeCappedMetricCache.child ..).mp live
          exact visit_ j part state cm good well paid
      have ready := ((NativeCappedMetricCache.group ..).mp cache).2
      obtain ⟨cm,stored,stable,ret,paid⟩ := NativeCappedLicensedFrames.frames slots leaders g.gaps g.directory need g.range P seed serve
        visit.frames laws (fun _ _ prior => prior) initial mask bank ready old
      refine ⟨paid,cm,stored,stable,?_⟩
      intro cache kept
      change (if NativeColdProgram.retain visit.saved then some _ else none)=some cache at kept
      split at kept
      · rename_i hot;obtain rfl := Option.some.inj kept
        apply (NativeCappedMetricCache.group ..).mpr
        refine ⟨?_,ret⟩
        change NativeCappedMetricCache.entry (price) g name ⟨q.1,visit.saved,finish.opened,finish.items⟩
        unfold NativeCappedMetricCache.entry
        cases current : visit.saved with
        | none =>
          obtain ⟨source,empty,items⟩ := inside.2.2 current
          refine ⟨source,?_⟩
          change (NativeCappedProgram.frames slots leaders g.gaps g.directory serve visit.frames initial).items=[.cold g.range]
          rw [show visit.frames=[] from empty];exact items
        | some m => exact inside.2.1 m current
      · contradiction

include ok in
theorem run (k : Nat) {t} (p : Program G pts h k t) (zone : Range h) (name : Site t → Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (road : Licensed k p name) (fits : Matches k p zone)
    (win : Window) (path : Path full t) (links : ∀x,loc.handle (path.embed x)=name x)
    (mem : Saved k p) (s : State A T full h) (mask : Index h → Prop) (bank : Bank slots s mask)
    (cache : (data (price) k p name mem).Current zone mask) (cover : Cover (price) name win.2.cap) (old : P s) :
    Answer (point:=point) slots loc prices src k p name zone mask (NativeCappedKernel.run slots leaders (visitor) k p win path mem s) := by
  exact observed_run slots leaders loc rows prices src ok (fun _ => rows) (fun _ => rfl)
    k p zone name shape layout road fits win path links mem s mask bank cache cover old

end UndirectedSSSP.NativeCappedMetricExecution
