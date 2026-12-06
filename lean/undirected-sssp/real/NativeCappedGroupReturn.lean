import NativeCappedGroupLaunch
import NativeCappedEvents

/-! A whole group call either preserves its concrete recursive cache at
the next parent boundary or retires every one of its named leaves. A
parent window admitting its permanent cap necessarily takes the latter
branch. Child calls are the actual implementations in the interpreter. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeCappedGroupReturn

open scoped NNReal
open NativeColdProgram (Group Program Saved Window Loop fee)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent Frame)
open NativeClockPhysical (Path)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own embed)
open NativeSplitBlocks (Index)
open NativeCappedChildService (Request Answer home parked dispatch Subprogram)
open NativeCappedKernel (Visitor)
open NativeCappedVisitor (Law)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A)
variable (shape : Shape slots leaders (k+1) (.inr g) name)
variable (visitor : Visitor A T full h) (real : Site full → Option A) (law : Law real visitor)
variable (win : Window) (path : Path full t) (links : ∀x,real (path.embed x)=name x)
variable (cache : Saved (k+1) (.inr g)) (s : State A T full h)
local notation "P" => win.2
local notation "latest" => NativeCappedProgram.refresh g.range cache.cursor cache.first (P).lo s
local notation "visit" => NativeClockMachine.enter g.width g.positive g.reserve P cache.cursor (fun _ => some (latest).1)
local notation "services" => dispatch slots leaders g visitor path
include law links

omit law links [DecidableEq A] in
theorem closedCap (p : Parent tag) (end_ : (NativeColdObservation.limit p).isSome) : p.hi.Admits p.cap := by
  obtain ⟨z,yes⟩ := Option.isSome_iff_exists.mp end_
  have valid := (NativeColdObservation.admitted p yes).2
  rwa [NativeCappedEvents.last p yes] at valid

theorem group (inside : (P).lo≤(P).hi.endpoint)
    (ready : Request slots leaders (k+1) (.inr g) name shape P cache s.store.machine.finished)
    (kids : ∀f∈(visit).frames,Subprogram slots leaders g name shape visitor path f) :
    Answer slots leaders (k+1) (.inr g) name shape P
      (NativeCappedKernel.run slots leaders visitor (k+1) (.inr g) win path cache s) := by
  obtain ⟨o,stock⟩ := NativeCappedGroupLaunch.prepared slots leaders g name shape P cache s inside ready
  let start : Loop A T full h g.count (NativeCappedChildService.Memo g) :=
    ⟨fee s (1+(latest).2+(visit).tested+(visit).setup+(visit).probes),cache.opened,cache.items⟩
  let after_ := NativeCappedProgram.frames slots leaders g.gaps g.directory services (visit).frames start
  have chain : NativeCappedContacts.Chain (max o.at_ (P).lo) (min (P).hi.endpoint o.entry.cap) ((visit).frames.map Frame.slice) := by
    rw [congrArg (fun v : NativeClockMachine.Visit g.width => v.frames.map Frame.slice) o.chosen]
    exact NativeCappedContacts.advanced _ _ _ _ _ _ _ o.cursor o.fits
  have laws (f) (mem : f∈(visit).frames) : NativeCappedFrameChain.Laws (home g name)
      (fun b => parked slots leaders g name shape b o.entry.cap) services f := by
    have origin : f.cap=o.entry.cap := by
      rw [o.chosen] at mem
      obtain ⟨cell,_,rfl⟩ := List.mem_map.mp mem
      rfl
    rw [←origin]
    exact NativeCappedChildService.laws slots leaders g name shape visitor real law path links f (kids f mem)
  have folded := NativeCappedFrameChain.frames shape.1.bands slots leaders g.gaps g.directory shape.1.places (home g name)
    shape.1.named (fun b => parked slots leaders g name shape b o.entry.cap) (fun b => NativeCappedChildService.localPark slots leaders g name shape b o.entry.cap)
    services (visit).frames _ _ chain laws start stock
  let result := NativeCappedKernel.run slots leaders visitor (k+1) (.inr g) win path cache s
  let saved : NativeColdProgram.Local h g.count (NativeCappedChildService.Memo g) :=
    ⟨(latest).1,(visit).saved,after_.opened,after_.items⟩
  have machine : result.1=after_.physical := rfl
  have memo : result.2=(if NativeColdProgram.retain (visit).saved then some saved else none) := rfl
  change Answer slots leaders (k+1) (.inr g) name shape P result
  rcases NativeCappedPause.outcome o with ⟨spent,has⟩|⟨m,here,active,cap,pending,open_⟩
  · have retired := (folded.2 has).2
    have none_ : result.2=none := by rw [memo,spent];rfl
    exact ⟨fun _ a owns => by
      obtain ⟨i,home_⟩ := shape.1.covered a owns
      exact retired i a home_,fun mem h => by rw [none_] at h;contradiction,fun _ => none_⟩
  · have future : (P).hi.endpoint≤o.entry.cap := cap ▸ pending.current
    have live : result.2=some saved := by rw [memo,active];rfl
    refine ⟨fun absent => by rw [live] at absent;contradiction,?_,?_⟩
    · intro mem eq
      have which := Option.some.inj (eq.symm.trans live)
      subst mem
      refine ⟨m,here,pending,?_⟩
      rw [cap]
      have valid := folded.1
      rw [min_eq_left future] at valid
      exact valid
    · intro end_
      exact (open_ ((P).hi.downward pending.cap (closedCap P end_))).elim

end UndirectedSSSP.NativeCappedGroupReturn
