import NativeCappedGridResidency

/-! Initialize or restore the strong recursive grid invariant at the actual group opening. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedGridLaunch
open scoped NNReal
open NativeColdProgram (Program Group Window Saved fresh)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (GroupData)
open NativeCappedChildService (home)
open NativeCappedGridResidency (Request Kept Normal parked)
open NativeCappedFenceCache (data)
open NativeCappedFenceSweep (Bank)
open NativeCappedFrontierFloor (Above)
open NativeCappedNormalizedCursor (Registered Carries)
open NativeCappedPause (Opening)
open NativeCappedWaitingLedger (rent)
open NativeCappedWaitingCash (income)
open NativeCappedWaitingCursor (left)
open NativeSplitBlocks (Index)
open NativeAlignment (OnGrid)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {h k : Nat} {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h))
variable (g : Group G pts h (Program G pts h k) t) (name : Site t → Option A) (shape : Shape slots leaders (k+1) (.inr g) name)
variable (w : Window) (mem : Saved (k+1) (.inr g)) (s : State A T full h)
local notation "p" => w.2
local notation "quote_" => (NativeCappedProgram.refresh g.range mem.cursor mem.first (p).lo s).1
local notation "enter_" => NativeClockMachine.enter g.width g.positive g.reserve (p) mem.cursor (fun _ => some (quote_))
local notation "start_" => NativeCappedGroupWaiting.initial g w mem s
theorem prepared (base : ℝ) (reg : Registered base (p)) (fits : (p).hi.Admits (p).lo)
    (norm_ : Normal (k+1) (.inr g) w.1)
    (input : Request slots leaders (k+1) (.inr g) name shape base (p) mem s.store.machine.finished) :
    ∃o : Opening g.width g.positive (p) (enter_),
      NativeCappedCheckpoint.Stored shape.1.bands (home g name)
        (parked slots leaders g name shape o.entry.origin (max o.at_ (p).lo) o.entry.cap) mem.opened mem.items s.store.machine.finished ∧
      (∀m,(enter_).saved=some m→NativeCappedNormalizedCursor.Stored w.1 base g.width (p).cap (p).hi.endpoint m) ∧
      ∀f∈(enter_).frames, Registered o.entry.origin (NativeClockMachine.Parent.localCell f) := by
  have norm := norm_.1
  rcases input with ⟨seed,rfl,admitted,pending⟩|⟨real,m,saved,previous,stock⟩
  · let q := (NativeCappedProgram.refresh g.range none seed (p).lo s).1
    let start := (p).start g.width g.positive q g.reserve
    let m := NativeCappedNormalizedCursor.first g.width g.positive q g.reserve (p)
    have valid : NativeSchedule.Contains (p).lo (p).hi q := (NativeCappedLimits.reread g.range (p) seed admitted s).1
    have law := NativeClockMachine.initialized g.width g.positive q g.reserve shape.1.nonnegative (p) valid norm
    have open_ := NativeCappedNormalizedCursor.generated base g.width g.positive q g.reserve (p) reg valid norm
    have cap : q≤m.cap := le_min (le_add_of_nonneg_right shape.1.nonnegative) (NativeCappedPause.below (p) valid)
    let o : Opening g.width g.positive (p) (NativeClockMachine.enter g.width g.positive g.reserve (p) none (fun _ => some q)) :=
      ⟨m,start.1,1,start.2,by simp only [NativeClockMachine.enter,show (p).lo≤q ∧ (p).hi.Admits q from valid];rfl,
        rfl,open_.1,(max_le law.1 valid.1).trans (le_min (NativeSchedule.accepted_le valid.2) cap)⟩
    have steps := NativeCappedNormalizedCursor.descend o base reg open_.2.1 valid.2 (open_.2.2 _ rfl)
    exact ⟨o,NativeCappedCheckpoint.fresh shape.1.bands _ _ _ (fun i a ⟨x,named⟩ => pending a ⟨embed (g.route i) x,named⟩),steps.2.1,steps.1⟩
  · obtain ⟨original,cache_,live,_⟩ := real
    obtain rfl := Option.some.inj (saved.symm.trans cache_)
    obtain ⟨o,eq,lower⟩ := NativeCappedPause.resumed g.width g.positive (p) m live g.reserve (fun _ => some (quote_)) (NativeSchedule.accepted_le fits)
    let actual : Opening g.width g.positive (p) (enter_) := {o with
      chosen := by
        have begin_ : (enter_)=NativeClockMachine.enter g.width g.positive g.reserve (p) (some m) (fun _ => some (quote_)) := by generalize (quote_)=z;rw [saved]
        exact begin_.trans o.chosen}
    have reshaped : NativeCappedNormalizedCursor.Stored w.1 base g.width (p).cap (p).lo actual.entry := by
      change NativeCappedNormalizedCursor.Stored _ _ _ _ _ o.entry
      rwa [eq]
    have steps := NativeCappedNormalizedCursor.resumed actual base reg reshaped fits
    refine ⟨actual,?_,steps.2.1,steps.1⟩
    change NativeCappedCheckpoint.Stored _ _ (parked slots leaders g name shape o.entry.origin (max o.at_ (p).lo) o.entry.cap) _ _ _
    rw [eq,lower]
    exact stock

end UndirectedSSSP.NativeCappedGridLaunch
