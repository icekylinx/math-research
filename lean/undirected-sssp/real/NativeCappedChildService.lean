import NativeCappedShape
import NativeCappedVisitor
import NativeCappedFrameChain

/-! The recursive subprogram supplies the first-opening and warm
service laws of its parent. The saved sigma index is the actual child
index. An inclusive final parent frame closes both fresh and resumed
calls, and unrelated siblings keep exactly their retirement flags. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedChildService

open scoped NNReal
open NativeColdProgram (Program Group Saved Window fresh)
open NativeColdOrder (Service)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeColdPivot (Pivot)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeClockMachine (Parent Frame)
open NativeSplitBlocks (Index)
open NativeCappedShape (Own Shape Roster Valid embed)
open NativeCappedSpatial (Untouched MemoOK)
open NativeCappedKernel (Visitor)
open NativeCappedVisitor (Law)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))

def Request (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (w : Parent tag) (old : Saved k p) (fin : A → Bool) : Prop :=
  (∃z,old=fresh k p z ∧ NativeSchedule.Contains w.lo w.hi z ∧ ∀a,Own name a → fin a=false) ∨
    Valid slots leaders k p name shape w.lo w.cap old fin

structure Answer (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (w : Parent tag) (out : State A T full h × Option (Saved k p)) : Prop where
  done_ : out.2=none → ∀a,Own name a → out.1.store.machine.finished a=true
  saved : ∀mem,out.2=some mem → Valid slots leaders k p name shape w.hi.endpoint w.cap mem out.1.store.machine.finished
  final : (NativeColdObservation.limit w).isSome → out.2=none

variable (g : Group G pts h (Program G pts h k) t)
variable (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
variable [DecidableEq A] (visitor : Visitor A T full h) (real : Site full → Option A) (law : Law real visitor)
variable (path : Path full t) (links : ∀x,real (path.embed x)=name x)

abbrev Memo (g : Group G pts h (Program G pts h k) t) := (i : Fin (g.count+1)) × Saved k (g.child i)

def parked (bound cap : ℝ) : MemoOK A (Memo g) g.count := fun i mem fin =>
  mem.1=i ∧ Valid slots leaders k (g.child mem.1) (name ∘ embed (g.route mem.1)) (shape.2 mem.1) bound cap mem.2 fin

omit [DecidableEq A] in
theorem localPark (bound cap : ℝ) : NativeCappedSpatial.Local (fun i => Own (name ∘ embed (g.route i)))
    (parked slots leaders g name shape bound cap) := by
  rintro _ ⟨i,mem⟩ u v same ⟨rfl,old⟩
  exact ⟨rfl,NativeCappedShape.localValid slots leaders k _ _ _ bound cap mem same old⟩

def dispatch (f : Frame g.width) : Service A T full h g.count (Memo g) :=
  ⟨fun pivot => ⟨pivot.index,fresh k (g.child pivot.index) pivot.key⟩,
   fun _ mem s =>
     let i := mem.1
     let childPath := NativeColdTerminal.descend f (g.route i) path
     let result := NativeCappedKernel.run slots leaders visitor k (g.child i) ⟨_,.localCell f⟩ childPath mem.2 s
     (result.1,result.2.map fun next => ⟨i,next⟩)⟩

variable (f : Frame g.width)
local notation "below" => NativeColdTerminal.descend f
def home (i : Fin (g.count+1)) := Own (name ∘ embed (g.route i))
local notation "serv" => dispatch slots leaders g visitor path f
local notation "par" => (Parent.localCell f : Parent (some g.width))

def Subprogram : Prop := ∀i (mem : Saved k (g.child i)) (s : State A T full h),
  Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) par mem s.store.machine.finished →
  Answer slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) par
    (NativeCappedKernel.run slots leaders visitor k (g.child i) ⟨some g.width,par⟩ (below (g.route i) path) mem s)

variable (child : Subprogram slots leaders g name shape visitor path f)
include child law links
theorem serve (i : Fin (g.count+1)) (mem : Saved k (g.child i)) (s : State A T full h)
    (ready : Request slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) par mem s.store.machine.finished) :
    let out := (serv).visit i ⟨i,mem⟩ s
    NativeCappedResidency.Returned (home g name) (parked slots leaders g name shape f.slice.rightCut.endpoint f.cap) i s out ∧
      (NativeColdForce.finalCell f=true → out.2=none) := by
  let address := below (g.route i) path
  let result := NativeCappedKernel.run slots leaders visitor k (g.child i) ⟨some g.width,par⟩ address mem s
  have outcome : Answer slots leaders k (g.child i) (name ∘ embed (g.route i)) (shape.2 i) par result := child i mem s ready
  intro out
  have output : out.2=result.2.map (fun b => (⟨i,b⟩ : Memo g)) := rfl
  have physical : out.1=result.1 := rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j apart a owned
    apply NativeCappedVisitor.confined slots leaders real visitor law
    intro x isA
    rw [NativeCappedShape.embedded,links] at isA
    exact shape.1.separated j i apart a owned ⟨x,isA⟩
  · rw [output,physical]
    cases answer : result.2 with
    | none => exact outcome.done_ answer
    | some b => exact ⟨rfl,outcome.saved b answer⟩
  · intro end_
    have none_ := outcome.final (by simp [NativeColdObservation.limit,end_])
    rw [output,none_];rfl

theorem laws : NativeCappedFrameChain.Laws (home g name) (fun b => parked slots leaders g name shape b f.cap)
    (dispatch slots leaders g visitor path) f := by
  constructor
  · intro p eligible s empty
    exact (serve slots leaders g name shape visitor real law path links f child p.index _ s (.inl ⟨p.key,rfl,eligible,empty⟩)).1
  · rintro i ⟨j,mem⟩ s ⟨rfl,ready⟩
    exact (serve slots leaders g name shape visitor real law path links f child j mem s (.inr ready)).1
  · intro end_ p eligible s empty
    exact (serve slots leaders g name shape visitor real law path links f child p.index _ s (.inl ⟨p.key,rfl,eligible,empty⟩)).2 end_
  · rintro end_ i ⟨j,mem⟩ s ⟨rfl,ready⟩
    exact (serve slots leaders g name shape visitor real law path links f child j mem s (.inr ready)).2 end_

end UndirectedSSSP.NativeCappedChildService
