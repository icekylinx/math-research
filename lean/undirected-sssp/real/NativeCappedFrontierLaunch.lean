import NativeCappedGroupLaunch
import NativeCappedFenceCache
import NativeCappedTemporalLayout
import NativeCappedFrontierFloor

/-! The first actual clock slice starts below each pending handle.
A fresh group rereads its own isolated minimum, while a resumed
group uses its stored cursor's previously reached endpoint. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedFrontierLaunch

open scoped NNReal
open NativeColdProgram (Group Program Saved fresh)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (Layout GroupData)
open NativeSplitBlocks (Index)
open NativeCappedPause (Opening)
open NativeCappedCheckpoint (Stored)
open NativeCappedChildService (Request parked)
open NativeCappedFenceSweep (Bank)
open NativeCappedFenceCache (data)
open NativeCappedFrontierFloor (Above)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A)
variable (shape : Shape slots leaders (k+1) (.inr g) name)
variable (p : Parent tag) (mem : Saved (k+1) (.inr g)) (s : State A T full h)
local notation "home" => fun i => Own (name ∘ embed (g.route i))
local notation "z" => (NativeCappedProgram.refresh g.range mem.cursor mem.first p.lo s).1
local notation "entry" => NativeClockMachine.enter g.width g.positive g.reserve p mem.cursor (fun _ => some z)

theorem prepared (layout : GroupData slots g name) (bounds : p.lo≤p.hi.endpoint) (cuts : Index h → Prop)
    (bank : Bank slots s cuts) (fences : (data (k+1) (.inr g) mem).Current g.range cuts)
    (ready : Request slots leaders (k+1) (.inr g) name shape p mem s.store.machine.finished)
    (old : ∀a,Own name a → Above a p.lo s) :
    ∃o : Opening g.width g.positive p entry, Stored shape.1.bands (home)
      (parked slots leaders g name shape (max o.at_ p.lo) o.entry.cap) mem.opened mem.items s.store.machine.finished ∧
      ∀a,Own name a → Above a (max o.at_ p.lo) s := by
  rcases ready with ⟨seed,rfl,admitted,pending⟩|⟨resident,saved,active,stored⟩
  · let q := (NativeCappedProgram.refresh g.range none seed p.lo s).1
    let start := p.start g.width g.positive q g.reserve
    let cap := min (q+g.reserve) p.cap
    let init : NativeClockMachine.Memo := ⟨q,start.1,cap,some start.1⟩
    have valid := (NativeCappedLimits.reread g.range p seed admitted s).1
    have first : start.1≤q := NativeCappedPause.start_le ..
    have covered : q≤cap := le_min (le_add_of_nonneg_right shape.1.nonnegative) (NativeCappedPause.below p valid)
    have advance : NativeClockMachine.enter g.width g.positive g.reserve p none (fun _ => some q)=
        NativeClockMachine.advance g.width g.positive p init 1 start.2 := by
      simp only [NativeClockMachine.enter,show p.lo≤q ∧ p.hi.Admits q from valid,true_and,↓reduceIte];rfl
    let o : Opening g.width g.positive p (NativeClockMachine.enter g.width g.positive g.reserve p none (fun _ => some q)) :=
      ⟨init,start.1,1,start.2,advance,rfl,min_le_right ..,(max_le first valid.1).trans (le_min (NativeSchedule.accepted_le valid.2) covered)⟩
    refine ⟨o,NativeCappedCheckpoint.fresh shape.1.bands _ _ _ (fun i a ⟨x,named⟩ => pending a ⟨embed (g.route i) x,named⟩),?_⟩
    have idle := ((NativeCappedFenceCache.flattened g.directory _ g.range _ cuts).mp fences).good (.cold g.range) List.mem_cons_self
    have active := (NativeCappedFenceSweep.cold ..).mp idle
    intro a ha live
    obtain ⟨i,owned⟩ := shape.1.covered a ha
    obtain ⟨x,within_,named⟩ := (layout.owned i _).mp owned
    have sub := NativeCappedScopedRanks.within shape.1.bands i
    rw [←shape.1.places.indexed i] at sub
    have at_ := NativeCappedProgram.current slots g.range seed p.lo s bank.1 bank.2 active x a
      ⟨sub.1.trans within_.1,within_.2.trans sub.2⟩ named
    obtain ⟨_,b,_,_,value,below,_⟩ := at_
    have lo := old a ha live
    have lowest : q≤s.store.machine.key a := by rw [show q=_ from value];exact max_le lo ((min_le_right ..).trans below)
    exact max_le (first.trans lowest) lo
  · obtain ⟨o,same,now⟩ := NativeCappedPause.resumed g.width g.positive p resident active g.reserve (fun _ => some z) bounds
    have cast : entry=NativeClockMachine.enter g.width g.positive g.reserve p (some resident) (fun _ => some z) := by
      generalize eq : z=quote;rw [saved]
    let restored : Opening g.width g.positive p entry := {o with chosen:=cast.trans o.chosen}
    refine ⟨restored,?_,?_⟩
    · change Stored shape.1.bands (home) (parked slots leaders g name shape (max o.at_ p.lo) o.entry.cap) _ _ _
      rw [now,same];exact stored
    · change ∀a,Own name a → Above a (max o.at_ p.lo) s
      rwa [now]

end UndirectedSSSP.NativeCappedFrontierLaunch
