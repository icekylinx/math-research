import NativeWarmInstall
import NativeSoftBodyNotifications

/-! Point decreases between observations. The ticket's live position chooses its
donor, whose handled heap and warm proxy are both updated. A flush takes the
actual generation list for one body, reads each raw price once and returns the
unplaced tickets for dispatch. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPriorityUpdates
open scoped NNReal
open HandledHeap (Site decrease liveSet)
open NativeDonorBank (Bin Bank Local set read_set potential)
open NativeWarmCharges (Store energy)
open HeapDeleteCost (workPotential)

variable {n g b : Nat}

def lower (bin : Bin n ℝ) (x : Site n) (price : ℝ) : Bin n ℝ × Nat :=
  match bin.donor.key.get x with
  | none => (bin,1)
  | some old =>
    if price < old then
      let moved := decrease bin.donor x price
      ({bin with donor := moved.1},1+moved.2)
    else (bin,1)

theorem lower_spec (bin : Bin n ℝ) (ok : Local bin) (x : Site n) (price : ℝ) :
    let out := lower bin x price
    Local out.1 ∧ liveSet out.1.donor.forest=liveSet bin.donor.forest ∧ out.1.parent=bin.parent ∧
      (∀y, out.1.donor.key.get y = if y=x then (bin.donor.key.get x).map (min price) else bin.donor.key.get y) ∧
      out.2+2*workPotential out.1.donor.forest≤2*workPotential bin.donor.forest+57 := by
  cases found : bin.donor.key.get x with
  | none =>
    simp only [lower,found]
    exact ⟨ok,trivial,trivial,fun y => by by_cases h : y=x <;> simp [h,found],by omega⟩
  | some old =>
    by_cases cheap : price<old
    · simp only [lower,found,cheap,↓reduceIte,Option.map_some]
      have live := (ok.valid.keyLive x).mpr ⟨old,found⟩
      have members := HeapDonorOccurrence.lower_members ok.valid found cheap.le
      have valid := HeapOfferReadiness.decrease_invariant ok.valid x old price live found cheap.le
      have cert := ok.cert.decrease x price ok.valid.parents live
      refine ⟨⟨valid,cert,members ▸ ok.count,ok.free⟩,members,trivial,?_,?_⟩
      · intro y
        rw [HeapDonorOccurrence.new_key,min_eq_left cheap.le]
      · have cost := HandledHeap.decrease_credit bin.donor x price ok.valid.parents live
        unfold workPotential
        omega
    · simp only [lower,found,cheap,↓reduceIte,Option.map_some,min_eq_right (le_of_not_gt cheap)]
      exact ⟨ok,trivial,trivial,fun y => by by_cases h : y=x <;> simp [h,found],by omega⟩

structure State (n g : Nat) where
  donors : Bank n g ℝ
  warm : Store g

def Good (routes : Vector NativeOwnerLedger.Route n) (s : State n g) :=
  NativeDonorBank.Good s.donors routes ∧ NativeWarmCharges.Good s.warm

def credit (s : State n g) := potential s.donors + energy g s.warm

structure Change (n g : Nat) where
  state : State n g
  unplaced : Option (Site n × ℝ)
  work : Nat

def resident (s : State n g) (i : Site g) (x : Site n) (price : ℝ) : Change n g :=
  let bin := lower (s.donors.bins.get i) x price
  let master := NativeWarmCharges.step g s.warm ⟨i,.offer price⟩
  ⟨⟨{s.donors with bins:=set s.donors.bins i bin.1},master.state⟩,none,bin.2+master.work+2⟩

def offer (s : State n g) (x : Site n) (price : ℝ) : Change n g :=
  match s.donors.position.get x with
  | none => ⟨s,some (x,price),1⟩
  | some i => resident s i x price

theorem resident_paid {routes : Vector NativeOwnerLedger.Route n} {s : State n g}
    (good : Good routes s) (i : Site g) (x : Site n) (price : ℝ) :
    let out := resident s i x price
    Good routes out.state ∧ out.work+credit out.state≤credit s+90 := by
  let bin := lower (s.donors.bins.get i) x price
  obtain ⟨ok,live,parent,_,cost⟩ := lower_spec (s.donors.bins.get i) (good.1.local_ i) x price
  let a : NativeWarmCharges.Action g := ⟨i,.offer price⟩
  let master := NativeWarmCharges.step g s.warm a
  have bound : (liveSet s.warm.master.forest).card≤g := by simpa using Finset.card_le_univ (liveSet s.warm.master.forest)
  have legal : NativeWarmCharges.Admissible (s.warm.slots.get i) a.op := by cases s.warm.slots.get i <;> trivial
  obtain ⟨valid,work⟩ := NativeWarmCharges.step_paid good.2 a g bound legal
  have zero : master.installs=0 := by
    change (NativeWarmCharges.choose (s.warm.slots.get i) (.offer price)).2=0
    cases s.warm.slots.get i <;> rfl
  change master.work+energy g master.state≤energy g s.warm+31+NativeWarmCharges.unit g*(3*master.installs) at work
  rw [zero] at work
  simp only [Nat.mul_zero,Nat.add_zero] at work
  let bank : Bank n g ℝ := {s.donors with bins:=set s.donors.bins i bin.1}
  have bankGood : NativeDonorBank.Good bank routes := by
    constructor
    · intro j
      change Local ((set s.donors.bins i bin.1).get j)
      rw [read_set]; split <;> first | exact ok | exact good.1.local_ _
    · intro j y
      change y∈liveSet ((set s.donors.bins i bin.1).get j).donor.forest ↔ s.donors.position.get y=some j
      rw [read_set]
      by_cases eq : j=i
      · subst j; simpa only [↓reduceIte,live,bin] using good.1.position i y
      · simpa only [ite_eq_right eq] using good.1.position j y
    · intro j y atSlot
      obtain ⟨ready,owned⟩ := good.1.owned j y atSlot
      refine ⟨ready,?_⟩
      change _=((set s.donors.bins i bin.1).get j).parent
      rw [read_set]
      split
      · rename_i eq; subst j; exact owned.trans parent.symm
      · exact owned
  have account := NativeDonorBank.sum_set s.donors.bins (fun z => 2*workPotential z.donor.forest) i bin.1
  change potential bank+2*workPotential (s.donors.bins.get i).donor.forest =
    potential s.donors+2*workPotential bin.1.donor.forest at account
  change bin.2+2*workPotential bin.1.donor.forest≤2*workPotential (s.donors.bins.get i).donor.forest+57 at cost
  refine ⟨⟨bankGood,valid⟩,?_⟩
  change bin.2+master.work+2+(potential bank+energy g master.state)≤potential s.donors+energy g s.warm+90
  omega

theorem offer_paid {routes : Vector NativeOwnerLedger.Route n} {s : State n g}
    (good : Good routes s) (x : Site n) (price : ℝ) :
    let out := offer s x price
    Good routes out.state ∧ out.work+credit out.state≤credit s+90 := by
  cases pos : s.donors.position.get x with
  | none => exact ⟨by simpa [offer,pos] using good,by simp [offer,pos]; omega⟩
  | some i => simpa only [offer,pos] using resident_paid good i x price

/-- Installed proxy prices witness and lower-bound the donor's actual keys. -/
def Least (bin : Bin n ℝ) (v : ℝ) : Prop :=
  (∃x,bin.donor.key.get x=some v) ∧ ∀x z,bin.donor.key.get x=some z → v≤z

def Synced (s : State n g) : Prop :=
  ∀i e,s.warm.slots.get i=some e → Least (s.donors.bins.get i) e.minimum

private theorem lower_least (bin : Bin n ℝ) (good : Local bin) (x : Site n) (z old prior : ℝ)
    (placed : bin.donor.key.get x=some old) (least : Least bin prior) :
    Least (lower bin x z).1 (min z prior) := by
  have key := (lower_spec bin good x z).2.2.2.1
  have small := least.2 x old placed
  constructor
  · by_cases picked : z≤prior
    · exact ⟨x,by rw [key,ite_eq_left rfl,placed,Option.map_some,min_eq_left (picked.trans small),min_eq_left picked]⟩
    · obtain ⟨y,found⟩ := least.1
      refine ⟨y,?_⟩
      rw [key,min_eq_right (le_of_not_ge picked)]
      by_cases eq : y=x
      · subst y
        rw [ite_eq_left rfl,found,Option.map_some,min_eq_right (le_of_not_ge picked)]
      · simpa only [ite_eq_right eq] using found
  · intro y w actual
    rw [key] at actual
    by_cases eq : y=x
    · subst y
      simp only [↓reduceIte,placed,Option.map_some,Option.some.injEq] at actual
      exact actual ▸ min_le_min_left z small
    · rw [ite_eq_right eq] at actual
      exact (min_le_right z prior).trans (least.2 y w actual)

private theorem reduce_min (e : NativeWarmResidency.Entry) (z : ℝ) :
    (e.reduce z).minimum=min z e.minimum := by
  by_cases cheap : z<e.minimum
  · simp [NativeWarmResidency.Entry.reduce,cheap,min_eq_left cheap.le]
  · simp [NativeWarmResidency.Entry.reduce,cheap,min_eq_right (le_of_not_gt cheap)]

theorem offer_synced {routes : Vector NativeOwnerLedger.Route n} {s : State n g} (good : Good routes s)
    (matched : Synced s) (x : Site n) (z : ℝ) : Synced (offer s x z).state := by
  cases pos : s.donors.position.get x with
  | none => simpa only [offer,pos] using matched
  | some i =>
    have member := (good.1.position i x).mpr pos
    have live : (s.donors.bins.get i).donor.forest.live.get x=true := (Finset.mem_filter.mp member).2
    obtain ⟨old,key⟩ := ((good.1.local_ i).valid.keyLive x).mp live
    simp only [offer,pos]
    intro j e seen
    change (set s.warm.slots i (NativeWarmCharges.choose (s.warm.slots.get i) (.offer z)).1).get j=some e at seen
    change Least ((set s.donors.bins i (lower (s.donors.bins.get i) x z).1).get j) e.minimum
    rw [read_set] at seen ⊢
    by_cases eq : j=i
    · subst j
      simp only [↓reduceIte] at seen ⊢
      cases prior : s.warm.slots.get i with
      | none => simp [prior,NativeWarmCharges.choose] at seen
      | some installed =>
        obtain rfl : installed.reduce z=e := Option.some.inj (by simpa only [prior,NativeWarmCharges.choose] using seen)
        rw [reduce_min]
        exact lower_least _ (good.1.local_ i) x z old installed.minimum key (matched i installed prior)
    · rw [ite_eq_right eq]
      exact matched j e (by simpa only [ite_eq_right eq] using seen)

open IndexedPassiveRetirement (Storage)
structure Flushed (n g : Nat) where
  state : State n g
  unplaced : List (Site n × ℝ)
  work : Nat

def consume (raw : Storage n ℝ≥0) (adjust : Site n → ℝ≥0 → ℝ) (s : State n g) :
    List (Site n) → Flushed n g
  | [] => ⟨s,[],0⟩
  | x::xs =>
    match raw.raw.get x with
    | none =>
      let tail := consume raw adjust s xs
      {tail with work:=2+tail.work}
    | some z =>
      let first := offer s x (adjust x z)
      let tail := consume raw adjust first.state xs
      ⟨tail.state,first.unplaced.elim tail.unplaced (·::tail.unplaced),2+first.work+tail.work⟩

theorem consume_paid (raw : Storage n ℝ≥0) (adjust : Site n → ℝ≥0 → ℝ)
    {routes : Vector NativeOwnerLedger.Route n} (s : State n g) (good : Good routes s) (xs : List (Site n)) :
    let out := consume raw adjust s xs
    Good routes out.state ∧ out.work+credit out.state≤credit s+92*xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨good,by simp [consume]⟩
  | cons x xs ih =>
    cases read : raw.raw.get x with
    | none =>
      obtain ⟨ok,paid⟩ := ih s good
      refine ⟨by simpa only [consume,read] using ok,?_⟩
      simp only [consume,read,List.length_cons]; omega
    | some z =>
      let first := offer s x (adjust x z)
      obtain ⟨valid,work⟩ := offer_paid good x (adjust x z)
      obtain ⟨ok,paid⟩ := ih first.state valid
      refine ⟨by simpa only [consume,read] using ok,?_⟩
      change first.work+credit first.state≤credit s+90 at work
      change (consume raw adjust first.state xs).work+credit (consume raw adjust first.state xs).state≤credit first.state+92*xs.length at paid
      simp only [consume,read,List.length_cons]
      change 2+first.work+(consume raw adjust first.state xs).work+
        credit (consume raw adjust first.state xs).state≤credit s+92*(xs.length+1)
      omega

theorem consume_synced (raw : Storage n ℝ≥0) (adjust : Site n → ℝ≥0 → ℝ)
    {routes : Vector NativeOwnerLedger.Route n} (s : State n g) (good : Good routes s) (matched : Synced s)
    (xs : List (Site n)) : Synced (consume raw adjust s xs).state := by
  induction xs generalizing s with
  | nil => exact matched
  | cons x xs ih =>
    cases read : raw.raw.get x with
    | none => simpa only [consume,read] using ih s good matched
    | some z =>
      simpa only [consume,read] using ih _ (offer_paid good x (adjust x z)).1 (offer_synced good matched x (adjust x z))

theorem unplaced (raw : Storage n ℝ≥0) (adjust : Site n → ℝ≥0 → ℝ)
    (s : State n g) (xs : List (Site n)) (y : Site n) (w : ℝ) :
    (y,w)∈(consume raw adjust s xs).unplaced ↔ y∈xs ∧ s.donors.position.get y=none ∧
      ∃v,raw.raw.get y=some v ∧ adjust y v=w := by
  induction xs generalizing s with
  | nil => simp [consume]
  | cons x xs ih =>
    cases read : raw.raw.get x with
    | none =>
      simp only [consume,read,ih,List.mem_cons]
      by_cases eq : y=x <;> simp_all
    | some z =>
      cases pos : s.donors.position.get x with
      | none =>
        simp only [consume,read,offer,pos,Option.elim_some,List.mem_cons,Prod.mk.injEq,ih]
        by_cases eq : y=x
        · subst y; simp [pos,read,eq_comm]
        · simp [eq]
      | some i =>
        let next := (resident s i x (adjust x z)).state
        simp only [consume,read,offer,pos]
        change (y,w)∈(consume raw adjust next xs).unplaced ↔ _
        rw [ih]
        change (y∈xs ∧ s.donors.position.get y=none ∧ _) ↔ _
        by_cases eq : y=x
        · subst y; simp [pos]
        · simp [eq]

def flush (inbox : NativeSoftBodyPending.Bank n b) (j : Fin b) (raw : Storage n ℝ≥0)
    (adjust : Site n → ℝ≥0 → ℝ) (s : State n g) :=
  let next := NativeSoftBodyPending.take inbox j
  (consume raw adjust s next.1,next.2)

/-- An actual body generation pays for the heap operations, with one credit
per still-pending handle. The number of donors and the universe of physical
addresses do not multiply the per-write allowance. -/
theorem flush_paid (inbox : NativeSoftBodyPending.Bank n b) (j : Fin b) (raw : Storage n ℝ≥0)
    (adjust : Site n → ℝ≥0 → ℝ) {routes : Vector NativeOwnerLedger.Route n} (s : State n g) (good : Good routes s) :
    let out := flush inbox j raw adjust s
    Good routes out.1.state ∧ out.1.work+credit out.1.state+92*NativeSoftBodyPending.volume out.2≤
      credit s+92*NativeSoftBodyPending.volume inbox := by
  have consumed := consume_paid raw adjust s good (NativeSoftBodyPending.take inbox j).1
  refine ⟨consumed.1,?_⟩
  have spent := NativeSoftBodyPending.take_work inbox j
  have paid := consumed.2
  dsimp only [flush]
  omega

end UndirectedSSSP.NativeSoftBodyPriorityUpdates
