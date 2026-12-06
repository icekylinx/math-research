import NativeCappedGridExecution
import NativeCappedFramesGuard

/-! The actual child cache supplies both its spatial license and its
persistent parent-grid license when the native sweep calls it. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedGridGuards
open scoped NNReal
open NativeColdPhysical (State)
open NativeColdProgram (Program Group Saved)
open NativeColdOffers (Handles)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (Layout)
open NativeCappedFenceCache (data nested)
open NativeCappedFenceSweep (Bank)
open NativeCappedChildService (home dispatch)
open NativeCappedGridResidency (Request Normal parked)
open NativeCappedNormalizedCursor (Registered)
open NativeCappedFrontierFloor (Above)
open NativeCappedFrontierDispatch (Business)
open NativeCappedProgramRanges (Matches)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedKernel (Visitor)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {k h : Nat} {t full : MarkTree.Tree ℝ} {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (real : Site full → Option A) (addr : A → Site full)
variable (visitor : Visitor A T full h) (P : State A T full h→Prop) (law : Business slots real addr visitor P)
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
variable (layout : Layout slots (k+1) (.inr g) name) (matching : ∀i,Matches k (g.child i) (g.directory.bounds.get i))
variable (path : Path full t) (links : ∀x,real (path.embed x)=name x) (faith : NativeCappedRouteCuts.Faithful path)
variable (f : Frame g.width) (base : ℝ) (span : f.slice.rightCut.Admits f.slice.lower)
variable (reg : Registered base (Parent.localCell f)) (norm : ∀i,Normal k (g.child i) (some g.width))
local notation "need" => nested g (fun i => data k (g.child i))
local notation "services" => dispatch slots leaders g visitor path f
local notation "par" => Parent.localCell f
local notation "before" => parked slots leaders g name shape base f.slice.lower f.cap
local notation "after_" => parked slots leaders g name shape base f.slice.rightCut.endpoint f.cap
include law layout matching links faith span reg norm in
theorem laws : NativeCappedFrontierFrame.Laws shape.1.bands slots leaders g.gaps g.directory f (home g name) (need) (before) (after_) (services) P := by
  have plain := NativeCappedFrontierDispatch.compiled slots leaders real addr visitor P law g name shape layout matching path links faith f
    (NativeSchedule.accepted_le span) (by
      intro i mem live mask bank fence req floor old
      apply NativeCappedFrontierExecution.run slots leaders real addr visitor P law k _ _ _ (shape.2 i) (layout.2 i) (matching i)
        ⟨_,par⟩ _ _ (NativeCappedRouteCuts.descended f (g.route i) path faith) mem live mask bank fence (NativeSchedule.accepted_le span) req floor old
      intro x;rw [NativeCappedShape.embedded,links];rfl)
  have strong := NativeCappedGridService.laws slots leaders visitor real law.roster g name shape base path links f span (by
    intro i mem live req
    apply NativeCappedGridExecution.kept slots leaders visitor real law.roster k _ _ (shape.2 i) ⟨_,par⟩ base reg (norm i) _ _ mem live span req
    intro x;rw [NativeCappedShape.embedded,links];rfl)
  refine ⟨⟨plain.scan.indexed,plain.scan.directory,plain.scan.owned,plain.scan.inside,
    NativeCappedGridResidency.localPark slots leaders g name shape _ _ _,strong.fresh,plain.scan.fences,plain.scan.charge,plain.scan.fresh⟩,
    NativeCappedGridResidency.localPark slots leaders g name shape _ _ _,strong.saved,plain.fence,?_⟩
  rintro i ⟨j,mem⟩ live mask bank good ⟨rfl,kept⟩ clock old
  exact plain.warm _ _ live mask bank good ⟨rfl,NativeCappedGridResidency.valid slots leaders k _ _ _ _ _ _ _ _ _ kept⟩ clock old

variable (goal : NativeCappedCallTrace.Call A T (NativeCappedChildService.Memo g) full h g.count→Prop)
def Enabled := ∀i (mem : Saved k (g.child i)) (s : State A T full h) (mask : Index h→Prop),
  Bank slots s mask → (data k (g.child i) mem).Current (g.directory.bounds.get i) mask →
  Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) base (par) mem s.store.machine.finished →
  (∀a,home g name i a→Above a f.slice.lower s) → P s → goal ⟨i,⟨i,mem⟩,s⟩

include matching in
theorem issued (seen : Enabled slots leaders P g name shape f base goal) :
    NativeCappedListGuard.Issued slots g.directory f (home g name) (need) (before) (services) P goal := by
  constructor
  · intro p due live mask bank idle unused clock old
    exact seen p.index _ live mask bank (NativeCappedFenceCache.initial k _ _ (matching p.index) p.key idle) (.inl ⟨p.key,rfl,due,unused⟩)
      (fun a owned => by simpa only [NativeCappedBandFrontier.boundary,lt_irrefl,ite_false] using clock p.index a owned) old
  · rintro _ ⟨i,mem⟩ live mask bank fence ⟨rfl,kept⟩ clock old
    exact seen i mem live mask bank ((NativeCappedFenceCache.hot ..).mp fence).2 (.inr kept)
      (fun a owned => by simpa only [NativeCappedBandFrontier.boundary,lt_irrefl,ite_false] using clock i a owned) old

end UndirectedSSSP.NativeCappedGridGuards
