import NativeCappedFrontierFrames
import NativeCappedFrontierLaunch
import NativeCappedExhaustion

/-! Concrete recursive child dispatch supplies the price, roster and
partition laws of the individual ordered physical frame. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeCappedFrontierDispatch

open scoped NNReal
open NativeColdProgram (Program Group Saved Window fee)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (Layout)
open NativeCappedFenceCache (data nested)
open NativeCappedFenceSweep (Bank Good)
open NativeCappedProgramRanges (Matches)
open NativeCappedChildService (Request home parked dispatch)
open NativeCappedFrontierFloor (Above)
open NativeCappedKernel (Visitor)
open NativeCappedBandFrontier (Frontier boundary)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {k : Nat} {full : MarkTree.Tree ℝ} {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (real : Site full → Option A) (addr : A → Site full)
variable (visitor : Visitor A T full h) (P : State A T full h → Prop)

structure Business : Prop where
  roster : NativeCappedVisitor.Law real visitor
  bank : NativeCappedFenceExecution.Preserves slots visitor
  exterior : NativeCappedFrontierFloor.Respects addr visitor
  inverse : ∀x a,real x=some a → addr a=x
  admin : ∀{s t},NativeCappedKeyDrops.Drops s t → P s → P t
  leaf : ∀x {tag} (p : Parent tag) cuts s,P s → (∀a,real x=some a → Above a p.lo s) →
    let out := (visitor x p cuts s).1
    P out ∧ ∀a,real x=some a → Above a p.hi.endpoint out

variable (law : Business slots real addr visitor P)
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
variable (layout : Layout slots (k+1) (.inr g) name) (matching : ∀i,Matches k (g.child i) (g.directory.bounds.get i))
variable (path : Path full t) (links : ∀x,real (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
variable (f : Frame g.width) (inside : f.slice.lower≤f.slice.rightCut.endpoint)
local notation "need" => nested g (fun i => data k (g.child i))
local notation "services" => dispatch slots leaders g visitor path
local notation "par" => (Parent.localCell f : Parent (some g.width))
local notation "below" => NativeColdTerminal.descend f
local notation "before" => parked slots leaders g name shape f.slice.lower f.cap
local notation "after_" => parked slots leaders g name shape f.slice.rightCut.endpoint f.cap
local notation "members" => home g name

def Children := ∀i (mem : Saved k (g.child i)) (s : State A T full h) (mask : Index h → Prop),
  Bank slots s mask → (data k (g.child i) mem).Current (g.directory.bounds.get i) mask →
  Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) par mem s.store.machine.finished →
  (∀a,members i a → Above a f.slice.lower s) → P s →
  let out := (NativeCappedKernel.run slots leaders visitor k (g.child i) ⟨_,par⟩ (below (g.route i) path) mem s).1
  P out ∧ ∀a,members i a → Above a f.slice.rightCut.endpoint out

variable (children : Children slots leaders visitor P g name shape path f)
include law layout links faith children in
private theorem serviced (i : Fin (g.count+1)) (mem : Saved k (g.child i)) (s : State A T full h) (mask : Index h → Prop)
    (bank : Bank slots s mask) (cache : (data k (g.child i) mem).Current (g.directory.bounds.get i) mask)
    (input : Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) par mem s.store.machine.finished)
    (clock : Frontier members f i.val s) (old : P s) :
    let out := ((services f).visit i ⟨i,mem⟩ s).1
    Frontier members f (i.val+1) out ∧ P out := by
  intro out
  have returned := children i mem s mask bank cache input (fun a own => by
    simpa only [boundary,lt_irrefl,ite_false] using clock i a own) old
  refine ⟨NativeCappedBandFrontier.next members f i s out clock returned.2 ?_,returned.1⟩
  intro j apart a here prior
  have names : real ∘ path.embed=name := funext links
  let cm := below (g.route i) path
  have childNames : real ∘ cm.embed=name ∘ embed (g.route i) := by
    funext x;rw [Function.comp_apply,NativeCappedShape.embedded,links];rfl
  apply NativeCappedExteriorFloor.run slots leaders real addr visitor law.exterior k (g.child i) ⟨_,par⟩ cm mem s a _
    (childNames ▸ layout.2 i) (childNames ▸ shape.1.separated j i apart a here) _ prior
  intro cuts
  have pos := NativeCappedExteriorFloor.siblings slots leaders real addr law.inverse g path f faith (names ▸ shape.1) (names ▸ layout.1) i j apart.symm a
    (names ▸ here) cuts
  change boundary f i.val j≤((below (g.route i) path).lift cuts (addr a)).endpoint
  rw [pos];by_cases behind : j.val<i.val <;> simp [boundary,behind,NativeSchedule.lowerCut]

include law matching in
private theorem bankVisit (i : Fin (g.count+1)) (mem : Saved k (g.child i)) (s : State A T full h) (mask : Index h → Prop)
    (bank : Bank slots s mask) (old : (data k (g.child i) mem).Current (g.directory.bounds.get i) mask) :
    NativeCappedFenceSweep.Visit slots g.directory (need) (services f) i ⟨i,mem⟩ s mask := by
  let hit := NativeCappedKernel.run slots leaders visitor k (g.child i) ⟨_,par⟩ (below (g.route i) path) mem s
  obtain ⟨new_,good,keep,saved⟩ := NativeCappedFenceExecution.run slots leaders visitor law.bank k (g.child i) _ (matching i)
    ⟨_,par⟩ (below (g.route i) path) mem s mask bank old
  refine ⟨new_,good,keep,?_⟩
  intro memo ret
  change hit.2.map (fun part => (⟨i,part⟩ : NativeCappedFenceCache.Memo g))=some memo at ret
  obtain ⟨part,found,rfl⟩ := Option.map_eq_some_iff.mp ret
  exact (NativeCappedFenceCache.hot ..).mpr ⟨rfl,saved part found⟩

include law layout matching links faith inside children in
theorem compiled : NativeCappedFrontierFrame.Laws shape.1.bands slots leaders g.gaps g.directory f (members) (need) (before) (after_) (services f) P := by
  have exhaustion := NativeCappedChildService.laws slots leaders g name shape visitor real law.roster path links f (by
    intro i mem state req
    apply NativeCappedExhaustion.run slots leaders visitor real law.roster k (g.child i) _ (shape.2 i) ⟨_,par⟩ (below (g.route i) path) _ mem state inside req
    intro x;rw [NativeCappedShape.embedded,links];rfl)
  have first (p : NativeColdPivot.Pivot A h g.count) (s : State A T full h) (mask : Index h → Prop) (bank : Bank slots s mask)
      (idle : NativeCappedPartitionStep.Idle mask (g.directory.bounds.get p.index)) :=
    bankVisit slots leaders real addr visitor P law g matching path f p.index _ s mask bank (NativeCappedFenceCache.initial k _ _ (matching p.index) p.key idle)
  constructor
  · refine ⟨shape.1.places.indexed,layout.1.directory,layout.1.owned,inside,
      NativeCappedChildService.localPark slots leaders g name shape _ _,exhaustion.fresh,first,?_,?_⟩
    · intro r bits state old;exact law.admin (NativeCappedKeyDrops.step slots g.gaps g.directory f leaders r bits state) old
    · intro p due s mask bank idle unused clock old
      exact serviced slots leaders real addr visitor P law g name shape layout path links faith f children p.index _ s mask bank
        (NativeCappedFenceCache.initial k _ _ (matching p.index) p.key idle) (.inl ⟨p.key,rfl,due,unused⟩) clock old
  · exact NativeCappedChildService.localPark slots leaders g name shape _ _
  · exact exhaustion.saved
  · rintro _ ⟨i,mem⟩ s mask bank active
    obtain ⟨rfl,ready⟩ := (NativeCappedFenceCache.hot ..).mp active
    exact bankVisit slots leaders real addr visitor P law g matching path f i mem s mask bank ready
  · rintro _ ⟨i,mem⟩ s mask bank active ⟨rfl,valid⟩ clock old
    exact serviced slots leaders real addr visitor P law g name shape layout path links faith f children i mem s mask bank
      ((NativeCappedFenceCache.hot ..).mp active).2 (.inr valid) clock old

end UndirectedSSSP.NativeCappedFrontierDispatch
