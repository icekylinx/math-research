import NativeCappedChildService

/-! Initialize the frontier from the real reread or resume it from
the resident cache. A new opening starts with a single untouched cold
range. A warm opening reuses the cursor, opened bits and frontier at
the exact time carried across the preceding parent boundary. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedGroupLaunch

open scoped NNReal
open NativeColdProgram (Group Program Saved)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Parent)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own embed)
open NativeSplitBlocks (Index)
open NativeCappedPause (Opening)
open NativeCappedCheckpoint (Stored)
open NativeCappedChildService (Request parked)
open OriginalOutput (Graph)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A)
variable (shape : Shape slots leaders (k+1) (.inr g) name) (p : Parent tag)
variable (cache : Saved (k+1) (.inr g)) (s : State A T full h)
local notation "home" => fun i => Own (name ∘ embed (g.route i))
local notation "z" => (NativeCappedProgram.refresh g.range cache.cursor cache.first p.lo s).1
local notation "entry" => NativeClockMachine.enter g.width g.positive g.reserve p cache.cursor (fun _ => some z)

theorem prepared (inhabited : p.lo≤p.hi.endpoint)
    (ready : Request slots leaders (k+1) (.inr g) name shape p cache s.store.machine.finished) :
    ∃o : Opening g.width g.positive p entry, Stored shape.1.bands (home)
      (parked slots leaders g name shape (max o.at_ p.lo) o.entry.cap) cache.opened cache.items s.store.machine.finished := by
  rcases ready with ⟨quote,rfl,inside,pending⟩|⟨m,saved,live,prior⟩
  · obtain ⟨o⟩ := NativeCappedPause.first g.width g.positive p g.range quote g.reserve s inside shape.1.nonnegative
    refine ⟨o,NativeCappedCheckpoint.fresh shape.1.bands _ _ _ ?_⟩
    rintro i a ⟨x,real⟩
    exact pending a ⟨embed (g.route i) x,real⟩
  · obtain ⟨o,same,now⟩ := NativeCappedPause.resumed g.width g.positive p m live g.reserve (fun _ => some z) inhabited
    have cast : entry=NativeClockMachine.enter g.width g.positive g.reserve p (some m) (fun _ => some z) := by
      generalize eq : z=price
      rw [saved]
    let restored : Opening g.width g.positive p entry := {o with chosen:=cast.trans o.chosen}
    refine ⟨restored,?_⟩
    change Stored shape.1.bands (home) (parked slots leaders g name shape (max o.at_ p.lo) o.entry.cap) _ _ _
    rw [same,now];exact prior

end UndirectedSSSP.NativeCappedGroupLaunch
