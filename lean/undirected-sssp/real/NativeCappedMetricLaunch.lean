import NativeCappedMetricCache

/-! The refreshed local activation price and the inherited physical
cap both cover the group's true shifted distances. The same bound
holds in every emitted frame and in the retained physical cursor. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedMetricLaunch

open scoped NNReal
open NativeColdProgram (Program Group Saved)
open NativeColdOffers (Handles)
open NativeColdPhysical (State physical)
open NativeColdIntervals (Range Includes)
open NativeClockMachine (Frame Parent)
open NativeClockGaps (Anchors Leg)
open NativeCappedShape (Shape Own embed Roster)
open NativeCappedMetricCache (entry Cover)
open NativeCappedTemporalLayout (GroupData)
open NativeCappedFenceSweep (Bank)
open NativeCappedReach (Owns)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph IsDistance)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (g : Group G pts h (Program G pts h k) t)
variable (name : Site t → Option A) (roster : Roster slots leaders g name) (layout : GroupData slots g name)

include roster layout in
theorem owns (a : A) : Own name a ↔ Owns slots g.range a := by
  constructor
  · intro belongs
    obtain ⟨i,member⟩ := roster.covered a belongs
    obtain ⟨x,inside,named⟩ := (layout.owned i a).mp member
    have sub := NativeCappedScopedRanks.within roster.bands i
    rw [←roster.places.indexed i] at sub
    exact ⟨x,⟨sub.1.trans inside.1,inside.2.trans sub.2⟩,named⟩
  · rintro ⟨x,where_,named⟩
    obtain ⟨i,_,here⟩ := layout.directory x a where_ named
    obtain ⟨y,found⟩ := (layout.owned i a).mpr ⟨x,here,named⟩
    exact ⟨embed (g.route i) y,found⟩

variable (src : V) (dist : V → ℝ≥0)
local notation "price" => pts.time dist

/- The potential may come from a larger graph. Only transport along each
actual leg is required to price the child from its refreshed entry. -/
variable (transport : ∀{a b} (leg : Leg G pts a b),pts.time dist b≤pts.time dist a+leg.cost)

include roster layout transport in
theorem entered_by_transport (roads : ∀a b,Own name a → Own name b → ∃road : Leg G pts a b,road.cost≤g.reserve)
    (p : Parent tag) (mem : Saved (k+1) (Sum.inr g)) (s : State A T full h) (mask : Index h → Prop) (bank : Bank slots s mask)
    (cache : (NativeCappedMetricCache.data (price) (k+1) (Sum.inr g) name mem).Current g.range mask)
    (lower : NativeCappedReach.Lower slots pts dist s) (inherited : Cover (price) name p.cap) :
    let z := (NativeCappedProgram.refresh g.range mem.cursor mem.first p.lo s).1
    let visit := NativeClockMachine.enter g.width g.positive g.reserve p mem.cursor (fun _ => some z)
    (∀f∈visit.frames,Cover (price) name f.cap) ∧ (∀saved,visit.saved=some saved → Cover (price) name saved.cap) ∧
      (visit.saved=none → NativeCappedMetricCache.Seed (price) name z ∧ visit.frames=[] ∧ mem.items=[.cold g.range]) := by
  intro z visit
  obtain ⟨basis,fences⟩ := (NativeCappedMetricCache.group ..).mp cache
  have advance (m : NativeClockMachine.Memo) (tests setup : Nat) (known : Cover (price) name m.cap)
      (eq : visit=NativeClockMachine.advance g.width g.positive p m tests setup) :
      (∀f∈visit.frames,Cover (price) name f.cap) ∧ (∀saved,visit.saved=some saved → Cover (price) name saved.cap) ∧
      (visit.saved=none → NativeCappedMetricCache.Seed (price) name z ∧ visit.frames=[] ∧ mem.items=[.cold g.range]) := by
    rw [eq]
    refine ⟨?_,?_,fun absent => by cases absent⟩
    · intro f hit;obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit;exact known
    · intro saved hit;obtain rfl := Option.some.inj hit;exact known
  cases current : mem.cursor with
  | some m =>
    apply advance m 0 0
    · simpa [entry,current] using basis
    · dsimp only [visit];rw [current];rfl
  | none =>
    have fresh : NativeCappedMetricCache.Seed (price) name mem.first ∧ mem.items=[.cold g.range] := by simpa [entry,current] using basis
    have idle := (NativeCappedFenceSweep.cold ..).mp (fences.good (.cold g.range) (by rw [fresh.2];exact List.mem_cons_self))
    obtain ⟨a,real,early⟩ := fresh.1
    obtain ⟨b,declared,quote⟩ := NativeCappedReach.refreshed slots g.range mem.first p.lo s bank.1 bank.2 idle dist lower
      ⟨a,(owns slots leaders g name roster layout a).mp real,early⟩
    have first : price b≤z := by simpa only [z,current] using quote
    have local_ : Cover (price) name (z+g.reserve) := by
      intro a named
      obtain ⟨road,cheap⟩ := roads b a ((owns slots leaders g name roster layout b).mpr declared) named
      exact (transport road).trans (add_le_add first cheap)
    by_cases accepted : p.lo≤z ∧ p.hi.Admits z
    · let start := p.start g.width g.positive z g.reserve
      let m : NativeClockMachine.Memo := ⟨z,start.1,min (z+g.reserve) p.cap,some start.1⟩
      apply advance m 1 start.2 (fun a there => le_min (local_ a there) (inherited a there))
      dsimp only [visit];rw [current];simp only [NativeClockMachine.enter,accepted,true_and,↓reduceIte];rfl
    · have empty : visit=⟨none,[],1,0,0⟩ := by
        dsimp only [visit];rw [current];simp only [NativeClockMachine.enter,accepted,↓reduceIte]
      rw [empty];exact ⟨(fun _ notIn => by cases notIn),(fun _ bad => by cases bad),fun _ => ⟨⟨b,(owns slots leaders g name roster layout b).mpr declared,first⟩,rfl,fresh.2⟩⟩

variable (metric : ∀v,IsDistance G src v (dist v))

include roster layout metric in
theorem entered (roads : ∀a b,Own name a → Own name b → ∃road : Leg G pts a b,road.cost≤g.reserve)
    (p : Parent tag) (mem : Saved (k+1) (Sum.inr g)) (s : State A T full h) (mask : Index h → Prop) (bank : Bank slots s mask)
    (cache : (NativeCappedMetricCache.data (price) (k+1) (Sum.inr g) name mem).Current g.range mask)
    (lower : NativeCappedReach.Lower slots pts dist s) (inherited : Cover (price) name p.cap) :
    let z := (NativeCappedProgram.refresh g.range mem.cursor mem.first p.lo s).1
    let visit := NativeClockMachine.enter g.width g.positive g.reserve p mem.cursor (fun _ => some z)
    (∀f∈visit.frames,Cover (price) name f.cap) ∧ (∀saved,visit.saved=some saved → Cover (price) name saved.cap) ∧
      (visit.saved=none → NativeCappedMetricCache.Seed (price) name z ∧ visit.frames=[] ∧ mem.items=[.cold g.range]) :=
  entered_by_transport slots leaders g name roster layout dist (fun leg => leg.transport src dist metric)
    roads p mem s mask bank cache lower inherited

end UndirectedSSSP.NativeCappedMetricLaunch
