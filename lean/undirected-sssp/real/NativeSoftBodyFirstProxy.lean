import NativeSoftBodyDonorSources
import NativeSoftBodyVisitCursor

/-! The first raw offer into an empty, currently warm donor can arrive
after its header has already been recorded. Read that saved header on
the actual transition and immediately install the attained minimum. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeSoftBodyFirstProxy
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeSoftBodyFusedLedger (Sound Receipt Bill)
open NativeSoftBodyLiveTransfer (Offer)
open NativeSoftBodyMatchedDonor (Pending)
open NativeOwnerLedger (Interval)
open NativeSoftBodyWarmOpenings (Header)
open NativeWarmResidency (Entry)
open NativeSoftBodyExpiryKeys (Sources)

structure Change (n m : Nat) where
  state : State n m
  unplaced : Option (Fin n × ℝ)
  attempted : Option (Fin m)
  bill : Bill
  checks : Nat

structure Selection (m : Nat) where
  group : Option (Fin m)
  checks : Nat

def select (dir : Directory n m) (cursor : WarmCursor.Cursor) (before after : State n m)
    (x : Fin n) : Selection m :=
  match after.world.donors.position.get x with
  | none => ⟨none,1⟩
  | some i =>
    if (before.world.donors.bins.get i).count=0 then
      if (dir.rows.get i).depth≤cursor.previous then
        if (after.master.slots.get i).isNone then ⟨some i,4⟩ else ⟨none,4⟩
      else ⟨none,3⟩
    else ⟨none,2⟩

abbrev candidate (dir : Directory n m) (cursor : WarmCursor.Cursor) (before after : State n m) (x : Fin n) :=
  (select dir cursor before after x).group

theorem select_checks (dir : Directory n m) (cursor : WarmCursor.Cursor) (before after : State n m)
    (x : Fin n) : (select dir cursor before after x).checks≤4 := by
  unfold select
  repeat' split
  all_goals first | exact (by decide : 1≤4) | exact (by decide : 2≤4) |
    exact (by decide : 3≤4) | exact (by decide : 4≤4)

theorem candidate_iff (dir : Directory n m) (cursor : WarmCursor.Cursor) (before after : State n m)
    (x : Fin n) (i : Fin m) :
    candidate dir cursor before after x=some i ↔ after.world.donors.position.get x=some i ∧
      (before.world.donors.bins.get i).count=0 ∧ (dir.rows.get i).depth≤cursor.previous ∧
      (after.master.slots.get i).isNone=true := by
  cases h : after.world.donors.position.get x with
  | none => simp [candidate,select,h]
  | some j =>
    by_cases eq : j=i
    · subst j
      by_cases empty : (before.world.donors.bins.get i).count=0 <;>
        by_cases warm : (dir.rows.get i).depth≤cursor.previous <;>
        by_cases fresh : (after.master.slots.get i).isNone=true <;>
        simp [candidate,select,h,empty,warm,fresh]
    · by_cases empty : (before.world.donors.bins.get j).count=0 <;>
        by_cases warm : (dir.rows.get j).depth≤cursor.previous <;>
        by_cases fresh : (after.master.slots.get j).isNone=true <;>
        simp [candidate,select,h,empty,warm,fresh,eq]

def resting (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (dir : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m) (x : Fin n) (z : ℝ) : Change n m :=
  let sent := NativeSoftBodyFusedRoster.submit dir s x z
  let first : Bill := {work:=sent.work,offers:=1}
  let pick := select dir cursor s sent.state x
  match pick.group with
  | none => ⟨sent.state,sent.unplaced,none,first,pick.checks⟩
  | some i =>
    let put := NativeSoftBodyFusedIntake.install owners headers dir.rows sent.state i
    ⟨put.state,sent.unplaced,some i,first.add {work:=put.work,openings:=1,installs:=put.installs},pick.checks⟩

private theorem priced (s : State n m) (good : NativeSoftBodyFusedDonor.Good s) (x : Fin n) (i : Fin m)
    (at_ : s.world.donors.position.get x=some i) :
    0<(s.world.donors.bins.get i).count ∧ ∃v,NativeWarmInstall.minimum (s.world.donors.bins.get i)=some v := by
  let b := s.world.donors.bins.get i
  have live := (good.world.bank.position i x).mpr at_
  have local_ := good.world.bank.local_ i
  refine ⟨?_,?_⟩
  · rw [←local_.count]
    exact Finset.card_pos.mpr ⟨x,live⟩
  · have least := local_.valid.minimum
    change HandledHeap.Minimum b.donor.key b.donor.minimum at least
    cases best : b.donor.minimum with
    | none =>
      rw [best] at least
      have on : b.donor.forest.live.get x=true := by simpa [HandledHeap.liveSet,b] using live
      obtain ⟨k,hk⟩ := (local_.valid.keyLive x).mp on
      have absent : b.donor.key.get x=none := least x
      rw [absent] at hk
      contradiction
    | some y =>
      rw [best] at least
      obtain ⟨k,present,_⟩ := least
      exact ⟨k,by change b.donor.minimum.bind (fun t => b.donor.key.get t)=some k;rw [best];exact present⟩

private theorem emptySlot (s : State n m) (ok : NativeSoftBodyFusedDonor.Good s) (synced : NativeSoftBodyFusedDonor.Synced s)
    (i : Fin m) (empty : (s.world.donors.bins.get i).count=0) : s.master.slots.get i=none := by
  cases seen : s.master.slots.get i with
  | none => rfl
  | some e =>
    obtain ⟨x,hit⟩ := (synced i e seen).1
    let bin := s.world.donors.bins.get i
    have on := ((ok.world.bank.local_ i).valid.keyLive x).mpr ⟨_,hit⟩
    have member : x∈HandledHeap.liveSet bin.donor.forest := by simpa [bin,HandledHeap.liveSet] using on
    have pos : 0<bin.count := (ok.world.bank.local_ i).count ▸ Finset.card_pos.mpr ⟨x,member⟩
    change bin.count=0 at empty
    omega

private theorem reduced (s : NativeWarmCharges.Store m) (j i : Fin m) (z : ℝ) (absent : s.slots.get i=none) :
    (NativeWarmCharges.step m s ⟨j,.offer z⟩).state.slots.get i=none := by
  change (NativeDonorBank.set s.slots j (NativeWarmCharges.choose (s.slots.get j) (.offer z)).1).get i=none
  rw [NativeDonorBank.read_set]
  by_cases at_ : i=j
  · subst i;simp [absent,NativeWarmCharges.choose]
  · simp [at_,absent]

private theorem offered (s : State n m) (x : Fin n) (i : Fin m) (z : ℝ) (absent : s.master.slots.get i=none) :
    (NativeSoftBodyFusedIntake.offer s x z).1.master.slots.get i=none := by
  cases pos : s.world.donors.position.get x with
  | none => simpa [NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,pos] using absent
  | some j => simpa [NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,pos,
      NativeSoftBodyPriorityUpdates.resident] using reduced s.master j i z absent

private theorem attached (s : State n m) (j : Fin m) (x : Fin n) (z : ℝ) (i : Fin m)
    (absent : s.master.slots.get i=none) : (NativeSoftBodyFusedIntake.attach s j x z).state.master.slots.get i=none := by
  unfold NativeSoftBodyFusedIntake.attach
  split
  · exact reduced s.master j i z absent
  · exact absent

private theorem submitted (dir : Directory n m) (s : State n m) (x : Fin n) (z : ℝ) (i : Fin m)
    (absent : s.master.slots.get i=none) : (NativeSoftBodyFusedRoster.submit dir s x z).state.master.slots.get i=none := by
  let charged := NativeSoftBodyFusedIntake.offer s x z
  have kept := offered s x i z absent
  unfold NativeSoftBodyFusedRoster.submit
  cases pass : charged.2.1 with
  | none => simpa only [show (NativeSoftBodyFusedIntake.offer s x z).2.1=none from pass] using kept
  | some pair =>
    obtain ⟨y,k⟩ := pair
    simp only [show (NativeSoftBodyFusedIntake.offer s x z).2.1=some (y,k) from pass]
    cases placed : dir.membership.get y with
    | none => exact kept
    | some j => exact attached charged.1 j y k i kept

theorem first (dir : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m) (ok : Sound dir.rows s)
    (x : Fin n) (z : ℝ) (i : Fin m) (wasEmpty : (s.world.donors.bins.get i).count=0)
    (received : (NativeSoftBodyFusedRoster.submit dir s x z).state.world.donors.position.get x=some i)
    (warm : (dir.rows.get i).depth≤cursor.previous) :
    candidate dir cursor s (NativeSoftBodyFusedRoster.submit dir s x z).state x=some i := by
  have vacant := emptySlot s ok.good ok.synced i wasEmpty
  exact (candidate_iff ..).mpr ⟨received,wasEmpty,warm,by rw [submitted dir s x z i vacant];rfl⟩

theorem installed (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (dir : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m) (good : Sound dir.rows s)
    (x : Fin n) (z : ℝ) (i : Fin m) (h : Header)
    (first : candidate dir cursor s (NativeSoftBodyFusedRoster.submit dir s x z).state x=some i)
    (recorded : NativeSoftBodyFusedIntake.read owners headers (dir.rows.get i)=some h)
    (positive : 0<(dir.rows.get i).width) :
    let received := (NativeSoftBodyFusedRoster.submit dir s x z).state
    let out := resting owners headers dir cursor s x z
    0<(received.world.donors.bins.get i).count ∧ out.bill.installs=1 ∧
      ∃v e,NativeWarmInstall.minimum (received.world.donors.bins.get i)=some v ∧
        out.state.master.slots.get i=some e ∧ e.minimum=v ∧
        NativeSoftBodyPriorityUpdates.Least (received.world.donors.bins.get i) v := by
  let arrived := (NativeSoftBodyFusedRoster.submit dir s x z).state
  let row := dir.rows.get i
  obtain ⟨at_,_,_,fresh⟩ := (candidate_iff dir cursor s arrived x i).mp first
  have newGood := (NativeSoftBodyFusedLedger.offer dir s good x z).1
  obtain ⟨nonempty,v,minimum⟩ := priced arrived newGood.good x i at_
  have slot : arrived.master.slots.get i=none := by
    cases hslot : arrived.master.slots.get i with
    | none => rfl
    | some e => simp [hslot] at fresh
  let e := NativeSoftBodyWarmOpenings.resident h row.left row.depth row.width v .tentative
  have least := NativeSoftBodyFusedIntake.minimum arrived newGood.good i v minimum
  change (select dir cursor s (NativeSoftBodyFusedRoster.submit dir s x z).state x).group=some i at first
  have value : NativeWarmInstall.minimum
      ((NativeSoftBodyFusedRoster.submit dir s x z).state.world.donors.bins.get i)=some v := minimum
  refine ⟨nonempty,?_,v,e,minimum,?_,rfl,least⟩
  · simp only [resting,first,NativeSoftBodyFusedIntake.install,recorded,value,positive,ite_true]
    change 0+(NativeWarmCharges.choose (arrived.master.slots.get i) (.install e)).2=1
    rw [slot];rfl
  · simp only [resting,first,NativeSoftBodyFusedIntake.install,recorded,value,positive,ite_true]
    change (NativeDonorBank.set arrived.master.slots i (NativeWarmCharges.choose (arrived.master.slots.get i) (.install e)).1).get i=some e
    rw [NativeDonorBank.read_set,if_pos rfl,slot]
    rfl

theorem checked (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (dir : Directory n m) (cursor : WarmCursor.Cursor) (s : State n m) (ok : Sound dir.rows s) (x : Fin n) (z : ℝ) :
    let out := resting owners headers dir cursor s x z
    Sound dir.rows out.state ∧ Receipt s out.state out.bill ∧ out.checks≤4 := by
  let sent := NativeSoftBodyFusedRoster.submit dir s x z
  obtain ⟨good,old⟩ := NativeSoftBodyFusedLedger.offer dir s ok x z
  have reads := select_checks dir cursor s sent.state x
  cases first : (select dir cursor s sent.state x).group with
  | none => simpa only [resting,show (select dir cursor s (NativeSoftBodyFusedRoster.submit dir s x z).state x).group=none from first] using
      And.intro good (And.intro old reads)
  | some i =>
    obtain ⟨later,opened⟩ := NativeSoftBodyFusedLedger.opening owners headers dir.rows sent.state good i
    simpa only [resting,show (select dir cursor s (NativeSoftBodyFusedRoster.submit dir s x z).state x).group=some i from first] using
      And.intro later (And.intro (NativeSoftBodyFusedLedger.compose old opened) reads)

/-- A suspended bin uses its live owner/position words. An address that
has already moved, or belongs to a different bin, is returned to the
current owner dispatcher. This branch has no access to a resting master. -/
structure Suspended (n m : Nat) where
  group : Fin m
  target : NativeSoftBodyOnlineOwner.Target
  pending : Pending n m

def suspended (a : Suspended n m) (v : Offer n) :
    Suspended n m × Option (NativeSoftBodyOnlineOwner.Vote n) × Option (Offer n) :=
  if a.pending.donor.owner.position.get v.ticket=some a.group then
    let changed := NativeSoftBodyMatchedDonor.offer a.target a.pending v
    (⟨a.group,a.target,changed.1⟩,changed.2,none)
  else (a,none,some v)

theorem active (a : Suspended n m) (v : Offer n) :
    (suspended a v).1.pending.detached=a.pending.detached := by
  unfold suspended;split <;> rfl

end UndirectedSSSP.NativeSoftBodyFirstProxy
