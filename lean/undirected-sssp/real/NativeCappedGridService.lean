import NativeCappedGridLaunch

/-! A registered parent frame requests a fresh or saved real child
and stores the child's strengthened clock invariant at the next
boundary. The native confinement and retirement facts supply the
remaining fields of the frame transition. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedGridService
open scoped NNReal
open NativeColdProgram (Program Group Saved)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape embed)
open NativeCappedKernel (Visitor)
open NativeCappedGridResidency (Request Kept parked)
open NativeCappedChildService (home dispatch)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (visitor : Visitor A T full h)
variable (real : Site full→Option A) (law : NativeCappedVisitor.Law real visitor)
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
variable (base : ℝ) (path : Path full t) (links : ∀x,real (path.embed x)=name x) (f : Frame g.width)
local notation "par" => Parent.localCell f
local notation "feed" => dispatch slots leaders g visitor path f
local notation "lowerPath" => NativeColdTerminal.descend f

def Children := ∀i (mem : Saved k (g.child i)) (s : State A T full h),
  Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) base (par) mem s.store.machine.finished →
  let out := NativeCappedKernel.run slots leaders visitor k (g.child i) ⟨_,par⟩ (lowerPath (g.route i) path) mem s
  ∀ret,out.2=some ret→Kept slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) (some g.width) base f.slice.rightCut.endpoint f.cap ret out.1.store.machine.finished

variable (span : f.slice.rightCut.Admits f.slice.lower)
variable (kids : Children slots leaders visitor g name shape base path f)
include law links span kids
theorem serve (i : Fin (g.count+1)) (mem : Saved k (g.child i)) (s : State A T full h)
    (input : Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) base (par) mem s.store.machine.finished) :
    let out := (feed).visit i ⟨i,mem⟩ s
    NativeCappedResidency.Returned (home g name) (parked slots leaders g name shape base f.slice.rightCut.endpoint f.cap) i s out ∧
    (NativeColdForce.finalCell f=true → out.2=none) := by
  let child := NativeCappedKernel.run slots leaders visitor k (g.child i) ⟨_,par⟩ (lowerPath (g.route i) path) mem s
  have plain := NativeCappedGridResidency.plain slots leaders k _ _ _ base (par) mem _ input
  have prior := NativeCappedChildService.serve slots leaders g name shape visitor real law path links f (by
    intro j cache live req
    apply NativeCappedExhaustion.run slots leaders visitor real law k _ _ _ ⟨_,par⟩ _ _ cache live (NativeSchedule.accepted_le span) req
    intro x;rw [NativeCappedShape.embedded,links];rfl) i mem s plain
  refine ⟨⟨prior.1.1,?_⟩,prior.2⟩
  have saved := kids i mem s input
  have eq : ((feed).visit i ⟨i,mem⟩ s).2=child.2.map (fun x => (⟨i,x⟩ : NativeCappedChildService.Memo g)) := rfl
  have old := prior.1.2
  rw [eq] at old ⊢
  cases got : child.2 with
  | none => simpa only [got,Option.map_none] using old
  | some x => exact ⟨rfl,saved x got⟩

theorem laws : NativeCappedFrameChain.Laws (home g name) (fun b => parked slots leaders g name shape base b f.cap) (dispatch slots leaders g visitor path) f := by
  constructor
  · intro p eligible s unused
    exact (serve slots leaders visitor real law g name shape base path links f span kids p.index _ s (.inl ⟨p.key,rfl,eligible,unused⟩)).1
  · rintro i ⟨j,mem⟩ s ⟨rfl,ready⟩
    exact (serve slots leaders visitor real law g name shape base path links f span kids j mem s (.inr ready)).1
  · intro end_ p eligible s unused
    exact (serve slots leaders visitor real law g name shape base path links f span kids p.index _ s (.inl ⟨p.key,rfl,eligible,unused⟩)).2 end_
  · rintro end_ i ⟨j,mem⟩ s ⟨rfl,ready⟩
    exact (serve slots leaders visitor real law g name shape base path links f span kids j mem s (.inr ready)).2 end_

end UndirectedSSSP.NativeCappedGridService
