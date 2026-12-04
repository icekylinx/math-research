import NativeCappedQuotes

/-! An actual range probe preserves the priced event book in all cases.
The priced model is compared to metric offsets only at genuine, named
registers. Normal first openings read a synchronized key, while a
forced first opening reads the inherited permanent cap. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedSplits

open scoped NNReal
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdOffers (Handles Synced)
open NativeColdPhysical (State physical)
open NativeColdIntervals (Range)
open NativeColdPivot (Directory Pivot)
open NativeClockMachine (Frame)
open NativeSplitBlocks (Index)
open NativeSplitInvariant (Correct)
open NativePhysicalCalendar (Addressing)
open OriginalOutput (Graph IsDistance)
open RoleBaselines (Model)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m)
variable (loc : Addressing A T g) (prices : Model V) (src : V)

def Named := ∀i a,slots.names.get i=some a → prices.baseline (loc.ports.template a).address=pts.time prices.distance a

def Representatives := ∀i,∃x,slots.names.get x=some (c.anchor.get i)

theorem step (metric : ∀v,IsDistance G src v (prices.distance v)) (access : NativeCappedQuotes.Access slots c d)
    (name : Named (pts:=pts) slots loc prices) (represent : Representatives slots c) {w} (f : Frame w)
    (cap : ∀i,NativeCappedReach.Covers slots (d.bounds.get i) pts prices.distance f.cap)
    (r : Range h) (tags : Vector Bool (m+1)) (s : State A T g h)
    (sync : Synced slots s.store) {mask} (ok : Correct 3 h s.store.bank mask)
    (prior : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical s)) :
    NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc
      (physical (NativeColdForce.step slots leaders c d f r tags s).physical) := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let tested := {s with store:={s.store with work:=s.store.work+got.work+8}}
  let ordinary := NativeColdPivot.step slots c d f r tags s
  have lower : NativeCappedReach.Lower slots pts prices.distance s := by
    intro x a hname;rw [←name x a hname];exact prior.2 a
  have anchored (i : Fin (m+1)) : prices.baseline (loc.ports.template (c.anchor.get i)).address=pts.time prices.distance (c.anchor.get i) := by
    obtain ⟨x,real⟩ := represent i; exact name x _ real
  have open_ (p : Pivot A h m) (selected : (NativeColdForce.step slots leaders c d f r tags s).pivot=some p)
      (state : State A T g h) (stored : Synced slots state.store) (valid : Correct 3 h state.store.bank mask)
      (old : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical state)) :
      NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical (NativeColdPivot.openChild slots c d f tags state p).physical) := by
    obtain ⟨real,cached,safe⟩ := NativeCappedQuotes.first slots c d prices s sync r f tags leaders lower access cap selected
    exact NativeCappedQuotes.opened slots c d loc prices src metric access anchored p real cached safe f tags state stored valid old
  cases pick : NativeColdPivot.pick slots d f r tags s got.state with
  | some pivot =>
    have normal : ordinary.pivot=some pivot := (NativeColdOrder.selected ..).trans pick
    have chosen : (NativeColdForce.step slots leaders c d f r tags s).pivot=some pivot := by
      rw [NativeColdForce.chosen,show (NativeColdPivot.step slots c d f r tags s).pivot=some pivot from normal];rfl
    have out : ordinary=NativeColdPivot.openChild slots c d f tags tested pivot := by
      simp only [ordinary,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some pivot from pick];rfl
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=some pivot from normal]
    change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical ordinary.physical)
    rw [out];exact open_ pivot chosen tested sync ok prior
  | none =>
    have normal : ordinary.pivot=none := (NativeColdOrder.selected ..).trans pick
    have out : ordinary=⟨tested,tags,none⟩ := by
      simp only [ordinary,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from pick];rfl
    cases last : NativeColdForce.finalCell f with
    | false =>
      simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from normal,last,Bool.false_eq_true,↓reduceIte]
      change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical ordinary.physical)
      rw [out];exact prior
    | true =>
      cases forced : NativeColdForce.next slots leaders d f r tags s with
      | none =>
        simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from normal,last,forced,↓reduceIte]
        change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical ordinary.physical)
        rw [out];exact prior
      | some pivot =>
        have chosen : (NativeColdForce.step slots leaders c d f r tags s).pivot=some pivot := by
          rw [NativeColdForce.chosen,show (NativeColdPivot.step slots c d f r tags s).pivot=none from normal];simp [last,forced]
        simp only [NativeColdForce.step,show (NativeColdPivot.step slots c d f r tags s).pivot=none from normal,last,forced,↓reduceIte]
        change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc
          (physical (NativeColdPivot.openChild slots c d f tags (NativeColdProgram.fee (NativeColdProgram.fee ordinary.physical 1) 8) pivot).physical)
        rw [out];exact open_ pivot chosen _ sync ok prior

end UndirectedSSSP.NativeCappedSplits
