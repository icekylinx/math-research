import NativeOrdinaryHandlePivot
import NativeCappedMetricExecution
import NativeCappedArchiveInvariant
import NativeOrdinaryHandleTerminal

/-! Induct over the installed ordinary kernel with an ambient path potential. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeOrdinaryHandleExecution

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
variable (dist : V→ℝ≥0)
local notation "price" => pts.time dist
local notation "visitor" => NativeCappedKernel.callback slots loc rows
variable (Q : ClosedPhysicalRoot.Book A T→List (NativePhysicalCalendar.Sample A T full)→Prop)
def Valid (s : State A T full h) := NativeOrdinaryHandlePivot.Lower (price) s ∧ Q s.store.machine.body s.samples
local notation "P" => Valid (pts:=pts) dist Q

variable (transport : ∀{a b} (leg : NativeClockGaps.Leg G pts a b),price b≤price a+leg.cost)
def LeafRule : Prop := ∀(x : Site full) {tag : Option ℝ} (p : Parent tag) (cuts : Site full→NativeCuts.Cut ℝ)
  (s : State A T full h) {mask : Index h→Prop},Bank slots s mask →
  (∀a,loc.handle x=some a → price a≤p.cap) → P s →
  P (NativeColdObservation.visit slots loc rows x p cuts s).1

variable (handleLaw : LeafRule (pts:=pts) slots loc rows dist Q)

include handleLaw in
theorem handleTerminal {tree : MarkTree.Tree ℝ} (t : Terminal tree) (name : Site tree→Option A) (win : Window) (path : Path full tree)
    (links : ∀x,loc.handle (path.embed x)=name x) (s : State A T full h) {mask} (bank : Bank slots s mask)
    (cover : Cover (price) name win.2.cap) (old : P s) :
    P (NativeCappedKernel.terminal (visitor) t win path s).1 :=
  NativeOrdinaryHandleTerminal.run slots (visitor) (Valid (h:=h) (pts:=pts) dist Q) (price) loc.handle
    (fun x {_} command cuts st mask bank bound old => handleLaw x command cuts (fee st 1) (mask:=mask) bank bound old)
    t name win path links s mask bank cover old

def Answer (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (zone : Range h) (mask : Index h → Prop)
    (out : State A T full h × Option (Saved k p)) :=
  P out.1 ∧ ∃next,Bank slots out.1 next ∧ Protect zone.first.val (zone.last.val+1) mask next ∧
    ∀mem,out.2=some mem → (data (price) k p name mem).Current zone next

include handleLaw transport in
theorem run (k : Nat) {t} (p : Program G pts h k t) (zone : Range h) (name : Site t → Option A)
    (shape : Shape slots leaders k p name) (layout : Layout slots k p name) (road : Licensed k p name) (fits : Matches k p zone)
    (win : Window) (path : Path full t) (links : ∀x,loc.handle (path.embed x)=name x)
    (mem : Saved k p) (s : State A T full h) (mask : Index h → Prop) (bank : Bank slots s mask)
    (cache : (data (price) k p name mem).Current zone mask) (cover : Cover (price) name win.2.cap) (old : P s) :
    Answer slots dist Q k p name zone mask (NativeCappedKernel.run slots leaders (visitor) k p win path mem s) := by
  induction k generalizing t zone win s mask with
  | zero =>
    exact ⟨handleTerminal (pts:=pts) slots loc rows dist Q handleLaw p name win path links s bank cover old,mask,
      NativeCappedFenceExecution.terminal slots _ (NativeCappedFenceExecution.physical slots loc rows) p win path s bank,
      fun _ _ live => live,fun _ _ => ⟨trivial,by simp [data]⟩⟩
  | succ k ih =>
    cases p with
    | inl p =>
      exact ⟨handleTerminal (pts:=pts) slots loc rows dist Q handleLaw p name win path links s bank cover old,mask,
        NativeCappedFenceExecution.terminal slots _ (NativeCappedFenceExecution.physical slots loc rows) p win path s bank,
        fun _ _ live => live,fun _ _ => ⟨trivial,by simp [data]⟩⟩
    | inr g =>
      obtain ⟨rfl,matching⟩ := fits
      let q := NativeCappedProgram.refresh g.range mem.cursor mem.first win.2.lo s
      let visit := NativeClockMachine.enter g.width g.positive g.reserve win.2 mem.cursor (fun _ => some q.1)
      let serve := dispatch slots leaders g (visitor) path
      let need := nested g (fun i => data (price) k (g.child i) (name ∘ embed (g.route i)))
      let home := fun i => Own (name ∘ embed (g.route i))
      let seed := NativeOrdinaryHandlePivot.Seed (h:=h) home (price)
      let start := fee s (1+q.2+visit.tested+visit.setup+visit.probes)
      let initial : NativeColdProgram.Loop A T full h g.count (NativeCappedChildService.Memo g) := ⟨start,mem.opened,mem.items⟩
      let finish := NativeCappedProgram.frames slots leaders g.gaps g.directory serve visit.frames initial
      have lower : NativeCappedReach.Lower slots pts dist s := fun _ a _ => old.1 a
      have inside := NativeCappedMetricLaunch.entered_by_transport slots leaders g name shape.1 layout.1 dist transport road.1
        win.2 mem s mask bank cache lower cover
      have laws (f : Frame g.width) (present : f∈visit.frames) : NativeCappedLicensedFrames.Local slots leaders g.gaps g.directory need g.range P seed f (serve f) := by
        have parent := inside.1 f present
        have visit_ (i : Fin (g.count+1)) (piece : Saved k (g.child i)) (state : State A T full h) (mask : Index h → Prop)
            (bank : Bank slots state mask) (live : (data (price) k (g.child i) (name ∘ embed (g.route i)) piece).Current (g.directory.bounds.get i) mask)
            (prior : P state) :
            NativeCappedFenceSweep.Visit slots g.directory need (serve f) i ⟨i,piece⟩ state mask ∧ P ((serve f).visit i ⟨i,piece⟩ state).1 := by
          let command : Window := ⟨_,.localCell f⟩
          let next := NativeColdTerminal.descend f (g.route i) path
          let result := NativeCappedKernel.run slots leaders (visitor) k (g.child i) command next piece state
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
            have prices_ := NativeOrdinaryHandlePivot.issued slots leaders g.gaps g.directory shape.1.bands shape.1.places
              home (price) layout.1.directory layout.1.owned transport road.2.1 f r bits state valid.1 valid.2 idle contained
              (fun i a ⟨x,real⟩ => parent a ⟨embed (g.route i) x,real⟩) paid.1
            have drop := NativeCappedKeyDrops.step slots g.gaps g.directory f leaders r bits state
            exact ⟨⟨prices_.1,NativeCappedArchiveInvariant.shrink Q drop paid.2⟩,prices_.2⟩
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


end UndirectedSSSP.NativeOrdinaryHandleExecution
