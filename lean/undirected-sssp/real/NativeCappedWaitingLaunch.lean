import NativeCappedWaitingCursor

/-! A newly launched group receives its fixed geometric allowance.
A resumed group has only the balance saved at its actual cursor. The
runtime opening and live-range comparison supply both the clock and
the frontier needed for the next debit. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeCappedWaitingLaunch
open scoped NNReal
open NativeColdProgram (Program Group Window Saved fresh)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeCappedShape (Shape Own embed)
open NativeCappedTemporalLayout (GroupData)
open NativeCappedChildService (Request parked home)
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
def available :=
  match mem.cursor with
  | none => income g.gaps g.width g.reserve
  | some saved => left shape.1.bands g.gaps g.width (some saved) (start_)

theorem prepared (layout : GroupData slots g name) (mask : Index h → Prop) (bank : Bank slots s mask)
    (fences : (data (k+1) (.inr g) mem).Current g.range mask)
    (ready : Request slots leaders (k+1) (.inr g) name shape (p) mem s.store.machine.finished)
    (clock : ∀a,Own name a→Above a (p).lo s) (fits : (p).hi.Admits (p).lo)
    (base : ℝ) (registered : Registered base (p)) (norm : ∀v,w.1=some v→(∃i:Nat,v=(i:ℝ)*g.width) ∨ 2*g.reserve<v)
    (cached : ∀m,mem.cursor=some m→NativeCappedNormalizedCursor.Stored w.1 base g.width (p).cap (p).lo m) :
    ∃o : Opening g.width g.positive (p) (enter_),
      NativeCappedCheckpoint.Stored shape.1.bands (home g name)
        (parked slots leaders g name shape (max o.at_ (p).lo) o.entry.cap) mem.opened mem.items s.store.machine.finished ∧
      (∀a,Own name a→Above a (max o.at_ (p).lo) s) ∧ Carries w.1 base g.width o.entry ∧
      (p).hi.Admits o.entry.first ∧ OnGrid o.entry.origin g.width o.at_ ∧
      rent shape.1.bands g.gaps g.width o.entry.cap o.at_ (start_)≤available slots leaders g name shape w mem s := by
  rcases ready with ⟨seed,rfl,admitted,pending⟩|⟨m,saved,live,stock⟩
  · let q := (NativeCappedProgram.refresh g.range none seed (p).lo s).1
    let start := (p).start g.width g.positive q g.reserve
    let m := NativeCappedNormalizedCursor.first g.width g.positive q g.reserve (p)
    have valid : NativeSchedule.Contains (p).lo (p).hi q := (NativeCappedLimits.reread g.range (p) seed admitted s).1
    have law := NativeClockMachine.initialized g.width g.positive q g.reserve shape.1.nonnegative (p) valid norm
    have open_ := NativeCappedNormalizedCursor.generated base g.width g.positive q g.reserve (p) registered valid norm
    have cap : q≤m.cap := le_min (le_add_of_nonneg_right shape.1.nonnegative) (NativeCappedPause.below (p) valid)
    let o : Opening g.width g.positive (p) (NativeClockMachine.enter g.width g.positive g.reserve (p) none (fun _ => some q)) :=
      ⟨m,start.1,1,start.2,by simp only [NativeClockMachine.enter,show (p).lo≤q ∧ (p).hi.Admits q from valid];rfl,
        rfl,open_.1,(max_le law.1 valid.1).trans (le_min (NativeSchedule.accepted_le valid.2) cap)⟩
    refine ⟨o,NativeCappedCheckpoint.fresh shape.1.bands _ _ _ (fun i a ⟨x,named⟩ => pending a ⟨embed (g.route i) x,named⟩),?_,
      open_.2.1,valid.2,open_.2.2 _ rfl,?_⟩
    · intro a owned unfinished
      obtain ⟨i,in_⟩ := shape.1.covered a owned
      obtain ⟨x,inside,named⟩ := (layout.owned i _).mp in_
      have parent := NativeCappedScopedRanks.within shape.1.bands i
      rw [←shape.1.places.indexed i] at parent
      have isolation := ((NativeCappedFenceCache.flattened g.directory _ g.range _ mask).mp fences).good (.cold g.range) List.mem_cons_self
      obtain ⟨_,_,_,_,price,below,_⟩ := NativeCappedProgram.current slots g.range seed (p).lo s bank.1 bank.2
        ((NativeCappedFenceSweep.cold ..).mp isolation) x a ⟨parent.1.trans inside.1,inside.2.trans parent.2⟩ named
      have bottom := clock a owned unfinished
      have min_ : q≤s.store.machine.key a := by rw [show q=_ from price];exact max_le bottom ((min_le_right ..).trans below)
      exact max_le (law.1.trans min_) bottom
    · exact NativeCappedWaitingCash.fresh shape.1.bands g.gaps g.width g.positive g.reserve m.cap start.1 q shape.1.nonnegative
        (min_le_left ..) law.2.1.le _
  · obtain ⟨o,eq,lower⟩ := NativeCappedPause.resumed g.width g.positive (p) m live g.reserve (fun _ => some (quote_)) (NativeSchedule.accepted_le fits)
    let actual : Opening g.width g.positive (p) (enter_) := {o with
      chosen := by
        have begin_ : (enter_)=NativeClockMachine.enter g.width g.positive g.reserve (p) (some m) (fun _ => some (quote_)) := by generalize (quote_)=z;rw [saved]
        exact begin_.trans o.chosen}
    have prev := cached m saved
    refine ⟨actual,?_,?_,eq.symm ▸ prev.inherits,?_,?_,?_⟩
    · change NativeCappedCheckpoint.Stored _ _ (parked slots leaders g name shape (max o.at_ (p).lo) o.entry.cap) _ _ _
      rw [lower,eq];exact stock
    · change ∀a,Own name a→Above a (max o.at_ (p).lo) s
      rwa [lower]
    · exact (p).hi.downward (eq.symm ▸ prev.first) fits
    · change OnGrid o.entry.origin g.width o.at_
      have cursor := o.cursor
      rw [eq] at cursor ⊢
      exact prev.nominal _ cursor
    · change rent _ _ _ o.entry.cap o.at_ _≤_
      unfold available
      rw [saved]
      change rent _ _ _ o.entry.cap o.at_ _≤left _ _ _ (some m) _
      have cursor := o.cursor
      rw [eq] at cursor
      simp only [left,cursor,eq,le_refl]

end UndirectedSSSP.NativeCappedWaitingLaunch
