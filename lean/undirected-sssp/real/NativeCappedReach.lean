import NativeCappedMemory

/-! A real first opening fixes a local permanent cap from the refreshed
blocked minimum and reachable physical phase coordinates. The inherited
parent cap and the child's own metric certificate each independently
cover every real clock that the child must serve. The old global MST
forcing value does not occur in this local cap estimate. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedReach

open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeColdOffers (Handles Synced)
open NativeColdPhysical (State)
open NativeColdIntervals (Range Includes)
open NativeSplitBlocks (Index)
open NativeSplitInvariant (Correct)
open NativeSplitScopes (Span)
open NativeClockMachine (Frame Parent)
open OriginalOutput (Graph IsDistance)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (r : Range h)

def Owns (a : A) := ∃i,Includes r i ∧ slots.names.get i=some a

def Diameter (G : Graph V ℝ≥0 I) (pts : Anchors A V) (s : ℝ) :=
  ∀ a b,Owns slots r a → Owns slots r b → ∃ route : Leg G pts a b,route.cost≤s

def Lower (pts : Anchors A V) (dist : V → ℝ≥0) (state : State A T g h) :=
  ∀i a,slots.names.get i=some a → pts.time dist a≤state.store.machine.key a

def Covers (pts : Anchors A V) (dist : V → ℝ≥0) (cap : ℝ) := ∀a,Owns slots r a → pts.time dist a≤cap

theorem transport (src : V) (dist : V → ℝ≥0) (metric : ∀v,IsDistance G src v (dist v)) (reserve z : ℝ)
    (span : Diameter slots r G pts reserve) (seed : ∃a,Owns slots r a ∧ pts.time dist a≤z) :
    Covers slots r pts dist (z+reserve) := by
  obtain ⟨a,here,early⟩ := seed
  intro b there_
  obtain ⟨route,covered⟩ := span a b here there_
  exact (route.transport src dist metric).trans (add_le_add early covered)

theorem refreshed (prior lo : ℝ) (s : State A T g h) {cuts : Index h → Prop} (saved : Synced slots s.store)
    (ok : Correct 3 h s.store.bank cuts) (span : Span cuts r.first r.last) (dist : V → ℝ≥0) (safe : Lower slots pts dist s)
    (seed : ∃a,Owns slots r a ∧ pts.time dist a≤prior) :
    let out := NativeCappedProgram.refresh r none prior lo s
    ∃a,Owns slots r a ∧ pts.time dist a≤out.1 := by
  obtain ⟨a,owned,low⟩ := seed
  obtain ⟨x,inside,named⟩ := owned
  obtain ⟨i,b,location,bName,value,_,_⟩ := NativeCappedProgram.current slots r prior lo s saved ok span x a inside named
  dsimp only
  rw [value]
  by_cases old : prior≤s.store.machine.key b
  · rw [min_eq_left old];exact ⟨a,⟨x,inside,named⟩,low.trans (le_max_right ..)⟩
  · rw [min_eq_right (le_of_not_ge old)]
    exact ⟨b,⟨i,location,bName⟩,(safe i b bName).trans (le_max_right ..)⟩

theorem permanent (w : ℝ) (pos : 0<w) (p : Parent tag) (reserve prior : ℝ) (s : State A T g h) {cuts : Index h → Prop}
    (sync : Synced slots s.store) (good : Correct 3 h s.store.bank cuts) (range : Span cuts r.first r.last)
    (src : V) (dist : V → ℝ≥0) (metric : ∀v,IsDistance G src v (dist v)) (safe : Lower slots pts dist s)
    (arrival : ∃a,Owns slots r a ∧ pts.time dist a≤prior) (roads : Diameter slots r G pts reserve)
    (inherited : Covers slots r pts dist p.cap) :
    let z := (NativeCappedProgram.refresh r none prior p.lo s).1
    p.lo≤z → p.hi.Admits z →
      ∃ mem,(NativeClockMachine.enter w pos reserve p none (fun _ => some z)).saved=some mem ∧
        mem.first=z ∧ mem.cap=min (z+reserve) p.cap ∧ Covers slots r pts dist mem.cap := by
  intro z lower upper
  have source := refreshed slots r prior p.lo s sync good range dist safe arrival
  have local_ := transport slots r src dist metric reserve z roads source
  let start := p.start w pos z reserve
  let mem : NativeClockMachine.Memo := ⟨z,start.1,min (z+reserve) p.cap,some start.1⟩
  let g_ : NativeLocalCursor.Grid := ⟨w,pos,mem.cap⟩
  let after_ := {mem with next:=(NativeLocalCursor.resume g_ p.lo p.hi mem.next).next}
  refine ⟨after_,?_,rfl,rfl,fun a belongs => le_min (local_ a belongs) (inherited a belongs)⟩
  simp only [NativeClockMachine.enter,show p.lo≤z ∧ p.hi.Admits z from ⟨lower,upper⟩]
  rfl

theorem source_force {n m : Nat} {s : Fin n} {es : ExecutableFrontend.InputEdges n m ℝ≥0}
    {mask : ExecutableFrontend.SourceMask es s} (q : mask.Quotient) (p : NativeGroupedSolve.Parameters)
    (D : NativeMemoryJobs.Forest q.addresses.size) (a : NativeMemoryJobs.Handle q D)
    (named : a.role∈NativeRoles.tickets (NativeRoles.table (NativeGroupedSolve.geometry q p)))
    (real : a.role.role.real=true) (dist : Fin q.addresses.size → ℝ≥0)
    (metric : ∀v,IsDistance (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source v (dist v)) :
    (NativeCappedMemory.anchors q p D).time dist a≤NativeCalibratedWindows.roleForce (NativeGroupedSolve.geometry q p)
      (NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q p)) a.role := by
  rw [NativeCappedMemory.baseline q p D a named real dist metric]
  exact NativeCalibratedWindows.force_ge (NativeGroupedSolve.geometry q p) _
    (NativeCopiedCalibration.upper_attained (NativeGroupedSolve.prepared q p)) dist metric a.role

end UndirectedSSSP.NativeCappedReach
