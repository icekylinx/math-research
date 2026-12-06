import NativeCappedMetricProgram
import NativeCappedBandFrontier

/-! Locate both ordinary minima and forced representatives inside the
current physical parent, then price their actual source and issued
adjacent-anchor offers using only the corresponding child's paths. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedMetricPivot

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
open OriginalOutput (Graph IsDistance)
open RoleBaselines (Model)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : Children G pts m) (d : Directory h m)
variable {zone : Range h} (bands : NativeColdBands.Children zone m) (places : NativeCappedBands.Located bands slots leaders d)

include places in
omit [DecidableEq A] in
theorem forcedLeaf (f : Frame w) (r : Range h) (bits : Vector Bool (m+1)) (s : State A T full h) {p : Pivot A h m}
    (found : NativeColdForce.next slots leaders d f r bits s=some p) (within_ : Within zone r) : Includes zone p.leaf := by
  let x := NativeColdForce.head (d.bounds.get 0).first (leaders[d.sentinel]?.getD r.first) r
  have eq : p.leaf=x := by
    unfold NativeColdForce.next at found
    change (do let a ← slots.names.get x
               let i ← NativeColdPivot.child d x
               if s.store.machine.finished a || bits.get i || !(NativeColdPivot.inside r (d.bounds.get i)) then none else some (⟨i,x,a,f.cap⟩ : Pivot A h m))=some p at found
    cases who : slots.names.get x with
    | none => simp [who] at found
    | some a =>
      cases where_ : NativeColdPivot.child d x with
      | none => simp [who,where_] at found
      | some i =>
        simp only [who,where_,bind,Option.bind_some] at found
        split at found
        · contradiction
        · obtain rfl := Option.some.inj found;rfl
  rw [eq]
  dsimp only [x,NativeColdForce.head]
  split
  · rw [places.leader];exact bands.inside 0
  · exact ⟨within_.1,r.ordered.trans within_.2⟩

variable (owns : Fin (m+1) → A → Prop) (loc : Addressing A T full) (prices : Model V) (src : V)
variable (directory : ∀x a,Includes zone x → slots.names.get x=some a → ∃i,NativeColdPivot.child d x=some i ∧ Includes (d.bounds.get i) x)
variable (owned : ∀i a,owns i a ↔ ∃x,Includes (d.bounds.get i) x ∧ slots.names.get x=some a)
variable (named : NativeCappedSplits.Named (pts:=pts) slots loc prices)

def Seed (p : Pivot A h m) := owns p.index p.handle ∧ pts.time prices.distance p.handle≤p.key

include directory owned named places in
theorem selected (f : Frame w) (r : Range h) (bits : Vector Bool (m+1)) (s : State A T full h) {mask : Index h → Prop}
    (bank : Bank slots s mask) (idle : Idle mask r) (contained : Within zone r) (covered : ∀i a,owns i a → pts.time prices.distance a≤f.cap)
    (prior : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical s))
    {p : Pivot A h m} (hit : (NativeColdForce.step slots leaders gaps d f r bits s).pivot=some p) : Seed (pts:=pts) owns prices p := by
  have assigned (p : Pivot A h m) (into : Includes zone p.leaf) (name : slots.names.get p.leaf=some p.handle)
      (cached : NativeColdPivot.child d p.leaf=some p.index) : owns p.index p.handle := by
    obtain ⟨j,which,range⟩ := directory _ _ into name
    obtain rfl := Option.some.inj (which.symm.trans cached)
    exact (owned p.index p.handle).mpr ⟨p.leaf,range,name⟩
  rw [NativeColdForce.chosen] at hit
  cases normal : (NativeColdPivot.step slots gaps d f r bits s).pivot with
  | some q =>
    obtain rfl := Option.some.inj (by simpa [normal] using hit : some q=some p)
    rw [NativeColdOrder.selected] at normal
    let got := (NativeSplitBank.query 3 h s.store.bank r.first r.last).state
    obtain ⟨leaf,name,price,_,_,cached,_,_⟩ := NativeColdPivot.found slots d f r bits s got normal
    obtain ⟨in_,value,_⟩ := NativeColdOffers.least bank.1 bank.2 r.first r.last idle
    have located : Includes zone q.leaf := leaf ▸ ⟨contained.1.trans in_.1,in_.2.trans contained.2⟩
    change NativeColdOffers.raw s.store.machine.key (slots.names.get got.1)=got.2 at value
    rw [←leaf,name,price] at value
    refine ⟨assigned _ located name cached,?_⟩
    rw [←named _ _ name,←WithTop.coe_inj.mp value];exact prior.2 q.handle
  | none =>
    cases last : NativeColdForce.finalCell f with
    | false => simp [normal,last] at hit
    | true =>
      have force_ : NativeColdForce.next slots leaders d f r bits s=some p := by simpa [normal,last] using hit
      obtain ⟨cap,name,cached,_⟩ := NativeColdForce.offered slots leaders d f r bits s force_
      have right := assigned _ (forcedLeaf slots leaders d bands places f r bits s force_ contained) name cached
      exact ⟨right,cap ▸ covered _ _ right⟩

theorem released (metric : ∀v,IsDistance G src v (prices.distance v))
    (road : ∀i a,owns i a → ∃r : Leg G pts a (gaps.anchor.get i),r.cost≤gaps.reserve.get i)
    (anchors : ∀i,prices.baseline (loc.ports.template (gaps.anchor.get i)).address=pts.time prices.distance (gaps.anchor.get i))
    (p : Pivot A h m) (paid : Seed (pts:=pts) owns prices p) (f : Frame w) (bits : Vector Bool (m+1)) (s : State A T full h)
    (old : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical s)) :
    NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical (NativeColdPivot.openChild slots gaps d f bits s p).physical) := by
  let os := NativeColdPhysical.messages gaps f bits p.index p.key
  let part := NativeColdIntervals.isolate s.store (d.bounds.get p.index)
  have isolated (r : Range h) : (NativeColdIntervals.isolate s.store r).machine=s.store.machine := by
    cases after_ : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,after_,NativeColdOffers.partition]
  have same := (NativeCappedKeyDrops.applyOffers slots part os).trans (congrArg (os.foldl WindowExhaustion.update) (isolated _))
  have actual : ∀o∈os,prices.baseline (loc.ports.template o.destination).address≤o.candidate := by
    intro o mem;obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨leg,cheap⟩ := road _ _ paid.1
    change prices.baseline (loc.ports.template (gaps.anchor.get q.target)).address≤_
    rw [anchors]
    exact (q.gap.transport src prices.distance metric).trans (add_le_add ((leg.transport src prices.distance metric).trans (add_le_add paid.2 cheap)) le_rfl)
  constructor
  · change NativePrices.BookOK prices G src point (os.foldl (NativeColdOffers.deliver slots) part).machine.body
    rw [same,(ClosedPhysicalRoot.delivered os s.store.machine).1];exact old.1
  · intro a
    change _≤(os.foldl (NativeColdOffers.deliver slots) part).machine.key a
    rw [same]
    exact NativePrices.apply_offers prices loc.ports (.leaf a) s.store.machine (fun b _ => old.2 b) os actual a rfl

include directory owned named places in
theorem issued (metric : ∀v,IsDistance G src v (prices.distance v))
    (road : ∀i a,owns i a → ∃r : Leg G pts a (gaps.anchor.get i),r.cost≤gaps.reserve.get i)
    (anchors : ∀i,prices.baseline (loc.ports.template (gaps.anchor.get i)).address=pts.time prices.distance (gaps.anchor.get i))
    (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T full h) {mask : Index h → Prop}
    (sync : NativeColdOffers.Synced slots s.store) (ok : NativeSplitInvariant.Correct 3 h s.store.bank mask) (idle : Idle mask r)
    (contained : Within zone r) (covered : ∀i a,owns i a → pts.time prices.distance a≤f.cap)
    (prior : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical s)) :
    let out := NativeColdForce.step slots leaders gaps d f r tags s
    NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical out.physical) ∧
      ∀p,out.pivot=some p → Seed (pts:=pts) owns prices p := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let tested := {s with store:={s.store with work:=s.store.work+got.work+8}}
  let ordinary := NativeColdPivot.step slots gaps d f r tags s
  have proved (p : Pivot A h m) (hit : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some p) :=
    selected slots leaders gaps d bands places owns loc prices src directory owned named f r tags s ⟨sync,ok⟩ idle contained covered prior hit
  refine ⟨?_,proved⟩
  have open_ (p : Pivot A h m) (hit : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some p)
      (state : State A T full h) (_stored : NativeColdOffers.Synced slots state.store)
      (_valid : NativeSplitInvariant.Correct 3 h state.store.bank mask)
      (old : NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical state)) :=
    released slots gaps d owns loc prices src metric road anchors p (proved p hit) f tags state old
  cases pick : NativeColdPivot.pick slots d f r tags s got.state with
  | some pivot =>
    have normal : ordinary.pivot=some pivot := (NativeColdOrder.selected ..).trans pick
    have chosen : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some pivot := by
      rw [NativeColdForce.chosen,show (NativeColdPivot.step slots gaps d f r tags s).pivot=some pivot from normal];rfl
    have out : ordinary=NativeColdPivot.openChild slots gaps d f tags tested pivot := by
      simp only [ordinary,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=some pivot from pick];rfl
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=some pivot from normal]
    change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical ordinary.physical)
    rw [out];exact open_ pivot chosen tested sync ok prior
  | none =>
    have normal : ordinary.pivot=none := (NativeColdOrder.selected ..).trans pick
    have out : ordinary=⟨tested,tags,none⟩ := by
      simp only [ordinary,NativeColdPivot.step,show NativeColdPivot.pick slots d f r tags s (NativeSplitBank.query 3 h s.store.bank r.first r.last).state=none from pick];rfl
    cases last : NativeColdForce.finalCell f with
    | false =>
      simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal,last,Bool.false_eq_true,↓reduceIte]
      change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical ordinary.physical)
      rw [out];exact prior
    | true =>
      cases forced : NativeColdForce.next slots leaders d f r tags s with
      | none =>
        simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal,last,forced,↓reduceIte]
        change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc (physical ordinary.physical)
        rw [out];exact prior
      | some pivot =>
        have chosen : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some pivot := by
          rw [NativeColdForce.chosen,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal];simp [last,forced]
        simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r tags s).pivot=none from normal,last,forced,↓reduceIte]
        change NativeRolePrices.Priced (g:=G) (src:=src) (point:=point) prices loc
          (physical (NativeColdPivot.openChild slots gaps d f tags (NativeColdProgram.fee (NativeColdProgram.fee ordinary.physical 1) 8) pivot).physical)
        rw [out];exact open_ pivot chosen _ sync ok prior

end UndirectedSSSP.NativeCappedMetricPivot
