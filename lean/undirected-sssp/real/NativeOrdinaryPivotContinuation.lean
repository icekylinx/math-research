import NativeOrdinaryHandlePivot

/-! Transport ambient key bounds through a normal or forced physical release after the issued pivot has been identified. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPivotContinuation

open scoped NNReal
open NativeColdPhysical (State physical)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory Pivot)
open NativeColdIntervals (Range Includes Within)
open NativeCappedFenceSweep (Bank)
open NativeCappedPartitionStep (Idle)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors Leg)
open NativeGapRelease (Children)
open NativePhysicalCalendar (Addressing)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
open NativeCappedMetricPivot (forcedLeaf)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : Children G pts m) (d : Directory h m)
open NativeOrdinaryHandlePivot (Lower Seed released)
variable (owns : Fin (m+1) → A → Prop) (price : A→ℝ)

theorem lower (transport : ∀{a b} (leg : Leg G pts a b),price b≤price a+leg.cost)
    (road : ∀i a,owns i a → ∃r : Leg G pts a (gaps.anchor.get i),r.cost≤gaps.reserve.get i)
    (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T full h)
    (prior : Lower price s)
    (proved : ∀p,(NativeColdForce.step slots leaders gaps d f r tags s).pivot=some p → Seed owns price p) :
    Lower price (NativeColdForce.step slots leaders gaps d f r tags s).physical := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let tested := {s with store:={s.store with work:=s.store.work+got.work+8}}
  let ordinary := NativeColdPivot.step slots gaps d f r tags s
  have open_ (p : Pivot A h m) (hit : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some p)
      (state : State A T full h)
      (old : Lower price state) :=
    released slots gaps d owns price transport road p (proved p hit) f tags state old
  cases pick : NativeColdPivot.pick slots d f r tags s got.state with
  | some pivot =>
    have normal : ordinary.pivot=some pivot := (NativeColdOrder.selected ..).trans pick
    have chosen : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some pivot := by
      rw [NativeColdForce.chosen,show (NativeColdPivot.step slots gaps d f r tags s).pivot=some pivot from normal];rfl
    have out : ordinary=NativeColdPivot.openChild slots gaps d f tags tested pivot := by
      simp only [ordinary,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some pivot from pick];rfl
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=some pivot from normal]
    change Lower price ordinary.physical
    rw [out];exact open_ pivot chosen tested prior
  | none =>
    have normal : ordinary.pivot=none := (NativeColdOrder.selected ..).trans pick
    have out : ordinary=⟨tested,tags,none⟩ := by
      simp only [ordinary,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from pick];rfl
    cases last : NativeColdForce.finalCell f with
    | false =>
      simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal,last,Bool.false_eq_true,↓reduceIte]
      change Lower price ordinary.physical
      rw [out];exact prior
    | true =>
      cases forced : NativeColdForce.next slots leaders d f r tags s with
      | none =>
        simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal,last,forced,↓reduceIte]
        change Lower price ordinary.physical
        rw [out];exact prior
      | some pivot =>
        have chosen : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some pivot := by
          rw [NativeColdForce.chosen,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal];simp [last,forced]
        simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal,last,forced,↓reduceIte]
        change Lower price (NativeColdPivot.openChild slots gaps d f tags (NativeColdProgram.fee (NativeColdProgram.fee ordinary.physical 1) 8) pivot).physical
        rw [out];exact open_ pivot chosen _ prior

end UndirectedSSSP.NativeOrdinaryPivotContinuation
