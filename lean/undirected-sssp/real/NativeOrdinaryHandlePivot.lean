import NativeCappedMetricPivot

/-! Price an actual pivot using ambient distances transported along the installed legs. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHandlePivot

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
variable {zone : Range h} (bands : NativeColdBands.Children zone m) (places : NativeCappedBands.Located bands slots leaders d)

variable (owns : Fin (m+1) → A → Prop) (price : A→ℝ)
variable (directory : ∀x a,Includes zone x → slots.names.get x=some a → ∃i,NativeColdPivot.child d x=some i ∧ Includes (d.bounds.get i) x)
variable (owned : ∀i a,owns i a ↔ ∃x,Includes (d.bounds.get i) x ∧ slots.names.get x=some a)

def Lower (s : State A T full h) := ∀a,price a≤s.store.machine.key a
def Seed (p : Pivot A h m) := owns p.index p.handle ∧ price p.handle≤p.key

include directory owned places in
theorem selected (f : Frame w) (r : Range h) (bits : Vector Bool (m+1)) (s : State A T full h) {mask : Index h → Prop}
    (bank : Bank slots s mask) (idle : Idle mask r) (contained : Within zone r) (covered : ∀i a,owns i a → price a≤f.cap)
    (prior : Lower price s)
    {p : Pivot A h m} (hit : (NativeColdForce.step slots leaders gaps d f r bits s).pivot=some p) : Seed owns price p := by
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
    rw [←WithTop.coe_inj.mp value];exact prior q.handle
  | none =>
    cases last : NativeColdForce.finalCell f with
    | false => simp [normal,last] at hit
    | true =>
      have force_ : NativeColdForce.next slots leaders d f r bits s=some p := by simpa [normal,last] using hit
      obtain ⟨cap,name,cached,_⟩ := NativeColdForce.offered slots leaders d f r bits s force_
      have right := assigned _ (forcedLeaf slots leaders d bands places f r bits s force_ contained) name cached
      exact ⟨right,cap ▸ covered _ _ right⟩

private theorem updated {B : Type} (os : List (WindowExhaustion.Offer A)) (m : WindowExhaustion.Machine A B)
    (old : ∀a,price a≤m.key a) (issued : ∀o∈os,price o.destination≤o.candidate) :
    ∀a,price a≤(os.foldl WindowExhaustion.update m).key a := by
  induction os generalizing m with
  | nil => exact old
  | cons o os ih =>
    apply ih (WindowExhaustion.update m o) _ (fun e he => issued e (List.mem_cons_of_mem _ he))
    intro a
    by_cases same : a=o.destination
    · subst a
      have cheap := issued o List.mem_cons_self
      have bound : price o.destination≤min (m.key o.destination)
        (max (m.reached o.destination) (max o.nativeFloor o.candidate)) :=
        le_min (old _) (cheap.trans ((le_max_right _ _).trans (le_max_right _ _)))
      simpa [WindowExhaustion.update] using bound
    · simpa [WindowExhaustion.update,same] using old a

variable (transport : ∀{a b} (leg : Leg G pts a b),price b≤price a+leg.cost)

include transport in
theorem released
    (road : ∀i a,owns i a → ∃r : Leg G pts a (gaps.anchor.get i),r.cost≤gaps.reserve.get i)
    (p : Pivot A h m) (paid : Seed owns price p) (f : Frame w) (bits : Vector Bool (m+1)) (s : State A T full h)
    (old : Lower price s) : Lower price (NativeColdPivot.openChild slots gaps d f bits s p).physical := by
  let os := NativeColdPhysical.messages gaps f bits p.index p.key
  let part := NativeColdIntervals.isolate s.store (d.bounds.get p.index)
  have isolated (r : Range h) : (NativeColdIntervals.isolate s.store r).machine=s.store.machine := by
    cases after_ : NativeSplitBlocks.next r.last <;> simp [NativeColdIntervals.isolate,after_,NativeColdOffers.partition]
  have same := (NativeCappedKeyDrops.applyOffers slots part os).trans (congrArg (os.foldl WindowExhaustion.update) (isolated _))
  have actual : ∀o∈os,price o.destination≤o.candidate := by
    intro o mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨leg,cheap⟩ := road _ _ paid.1
    exact (transport q.gap).trans (add_le_add ((transport leg).trans (add_le_add paid.2 cheap)) le_rfl)
  intro a
  change price a≤(os.foldl (NativeColdOffers.deliver slots) part).machine.key a
  rw [same]
  exact updated price os s.store.machine old actual a

include directory owned places transport in
theorem issued
    (road : ∀i a,owns i a → ∃r : Leg G pts a (gaps.anchor.get i),r.cost≤gaps.reserve.get i)
    (f : Frame w) (r : Range h) (tags : Vector Bool (m+1)) (s : State A T full h) {mask : Index h → Prop}
    (sync : NativeColdOffers.Synced slots s.store) (ok : NativeSplitInvariant.Correct 3 h s.store.bank mask) (idle : Idle mask r)
    (contained : Within zone r) (covered : ∀i a,owns i a → price a≤f.cap)
    (prior : Lower price s) :
    let out := NativeColdForce.step slots leaders gaps d f r tags s
    Lower price out.physical ∧
      ∀p,out.pivot=some p → Seed owns price p := by
  let got := NativeSplitBank.query 3 h s.store.bank r.first r.last
  let tested := {s with store:={s.store with work:=s.store.work+got.work+8}}
  let ordinary := NativeColdPivot.step slots gaps d f r tags s
  have proved (p : Pivot A h m) (hit : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some p) :=
    selected slots leaders gaps d bands places owns price directory owned f r tags s ⟨sync,ok⟩ idle contained covered prior hit
  refine ⟨?_,proved⟩
  have open_ (p : Pivot A h m) (hit : (NativeColdForce.step slots leaders gaps d f r tags s).pivot=some p)
      (state : State A T full h) (_stored : NativeColdOffers.Synced slots state.store)
      (_valid : NativeSplitInvariant.Correct 3 h state.store.bank mask)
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
    rw [out];exact open_ pivot chosen tested sync ok prior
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
        rw [out];exact open_ pivot chosen _ sync ok prior

end UndirectedSSSP.NativeOrdinaryHandlePivot
