import NativeSoftBodyMatchedInbox

/-! Track the prices physically installed in a handled donor through
sparse insertion, later decreases, the threshold sweep and expiry.
Every retained key comes from an actual input to this donor. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeSoftBodyDonorSources
open scoped NNReal
open NativeSoftBodyExpiryKeys (Sources Quoted)
open NativeSoftBodyFusedDonor (State Good)
open NativeSoftBodyFusedLedger (Sound)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyLiveTransfer (Offer)
open NativeDonorBank (Bin Local read_set)
open HeapDonorOccurrence (Opened)
open HandledHeap (Queue liveSet)
open NativeCuts (Cut)
open IndexedPassiveRetirement (Addressing Storage)

variable (F : Fin n → ℝ → Prop)

def Traced (q : Queue n ℝ) : Prop := ∀x z,q.key.get x=some z → F x z

theorem initial (tree : MarkTree.Tree ℝ) (site : Fin n→MarkTree.Site tree) (base m : Nat) :
    Sources F (NativeSoftBodyFusedIntake.initial tree site base m).world.donors :=
  NativeSoftBodyExpiryKeys.empty F

private theorem attached (s : State n m) (previous : Sources F s.world.donors)
    (i : Fin m) (x : Fin n) (v : ℝ) (raw : F x v) :
    Sources F (NativeSoftBodyFusedIntake.attach s i x v).state.world.donors := by
  unfold NativeSoftBodyFusedIntake.attach
  split
  · exact NativeSoftBodyExpiryKeys.attached F s.world.donors previous s.world.routes i x v raw
  · exact previous

theorem submitted (d : Directory n m) (s : State n m) (good : Good s) (previous : Sources F s.world.donors)
    (x : Fin n) (v : ℝ) (raw : F x v) :
    Sources F (NativeSoftBodyFusedRoster.submit d s x v).state.world.donors := by
  let joint : NativeSoftBodyPriorityUpdates.State n m := ⟨s.world.donors,s.master⟩
  have legal : NativeSoftBodyPriorityUpdates.Good s.world.routes joint := ⟨good.world.bank,good.master⟩
  let charged := NativeSoftBodyFusedIntake.offer s x v
  have old : Sources F charged.1.world.donors := NativeSoftBodyExpiryKeys.offered F joint legal previous x v raw
  unfold NativeSoftBodyFusedRoster.submit
  cases sent : charged.2.1 with
  | none => simpa only [show (NativeSoftBodyFusedIntake.offer s x v).2.1=none from sent] using old
  | some tag =>
    obtain ⟨y,z⟩ := tag
    have tag : (x,v)=(y,z) := by
      cases pos : s.world.donors.position.get x with
      | none =>
        have eq : some (x,v)=some (y,z) := by
          simpa [charged,NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,pos] using sent
        exact Option.some.inj eq
      | some i =>
        simp [charged,NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,pos,NativeSoftBodyPriorityUpdates.resident] at sent
    cases tag
    simp only [show (NativeSoftBodyFusedIntake.offer s x v).2.1=some (x,v) from sent]
    cases group : d.membership.get x with
    | none => exact old
    | some i => exact attached F charged.1 old i x v raw

private theorem decreased (s : Opened n ℝ) (test : ℝ→Bool) (ok : Traced F s.donor)
    (x : Fin n) (v : ℝ) (raw : F x v) :
    Traced F (HeapDonorOccurrence.offer test s x v).opened.donor := by
  unfold HeapDonorOccurrence.offer
  split
  · exact ok
  · split
    · exact ok
    · split
      · split
        · exact ok
        · intro y z seen
          rw [HeapDonorOccurrence.new_key] at seen
          by_cases same : y=x
          · subst y
            rw [if_pos rfl] at seen
            exact (Option.some.inj seen) ▸ raw
          · exact ok y z (by simpa only [if_neg same] using seen)
      · exact ok

private theorem updates (s : Opened n ℝ) (test : ℝ→Bool) (ok : Traced F s.donor)
    (xs : List (Fin n×ℝ)) (seen : ∀x z,(x,z)∈xs → F x z) :
    Traced F (HeapDonorOccurrence.updates test s xs).opened.donor := by
  induction xs generalizing s with
  | nil => exact ok
  | cons e es ih =>
    obtain ⟨x,z⟩ := e
    exact ih _ (decreased F s test ok x z (seen x z List.mem_cons_self))
      (fun y k hy => seen y k (List.mem_cons_of_mem _ hy))

theorem batch (b : Bin n ℝ) (good : Local b) (old : Traced F b.donor)
    (test : ℝ→Bool) (down : HeapThresholdReport.Downward test) (xs : List (Fin n×ℝ))
    (seen : ∀x z,(x,z)∈xs → F x z) :
    Traced F (HeapDonorOccurrence.run b.count b.donor test b.marks xs).final.donor := by
  let first := HeapDonorOccurrence.start b.count b.donor test b.marks
  let remaining := liveSet b.donor.forest \ first.released.toFinset
  let mid := HeapDonorOccurrence.updates test first.opened xs
  have keys := (HeapThresholdDrain.exact good.valid good.cert down b.count good.count.le).2.2.2.2
  have prior : Traced F first.opened.donor := by
    intro x z key
    change (HeapThresholdDrain.drain b.count b.donor test).queue.key.get x=some z at key
    rw [keys] at key
    cases read : b.donor.key.get x with
    | none => simp [read] at key
    | some u =>
      have same : u=z := by
        simp [read] at key
        exact key.1
      exact same ▸ old x u read
  have held := (HeapDonorOccurrence.start_holds good.valid good.cert down b.count good.count.le b.marks good.free).1
  have active := (HeapDonorOccurrence.updates_spec held xs).1
  have room : remaining.card≤b.count := (Finset.card_le_card Finset.sdiff_subset).trans good.count.le
  have final := (HeapDonorOccurrence.expire_spec active b.count room).2.2.2.2.1
  have carried := updates F first.opened test prior xs seen
  intro x z key
  change (HeapDonorOccurrence.expire b.count mid.opened).donor.key.get x=some z at key
  rw [final] at key
  split at key
  · contradiction
  · exact carried x z key

private theorem sameWorld (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (rows : Vector NativeSoftBodyFusedIntake.GroupRow m) (s : State n m) (i : Fin m) :
    (NativeSoftBodyFusedIntake.install owners headers rows s i).state.world=s.world := by
  cases hdr : NativeSoftBodyFusedIntake.read owners headers (rows.get i) <;>
    cases val : NativeWarmInstall.minimum (s.world.donors.bins.get i) <;>
      simp only [NativeSoftBodyFusedIntake.install,hdr,val] <;> first | rfl | split <;> rfl

theorem matched (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
    (rows : Vector NativeSoftBodyFusedIntake.GroupRow m) (s : State n m) (good : Good s)
    (past : Sources F s.world.donors) (i : Fin m) (cap : Cut ℝ) (region : NativeOwnerLedger.Interval)
    (test : Fin n→ℝ→Bool) (xs : List (Offer n))
    (written : ∀x z,(x,z)∈NativeSoftBodyLiveTransfer.raw xs → F x z) :
    let active := NativeSoftBodyMatchedInbox.receive s i cap region test xs
    let out := NativeSoftBodyMatchedDonor.close owners headers rows s i region active
    Sources F out.state.world.donors := by
  let active := NativeSoftBodyMatchedInbox.receive s i cap region test xs
  let local_ := NativeSoftBodyOpenOccurrence.expire active.donor.local_
  let bin := s.world.donors.bins.get i
  let stream := NativeSoftBodyLiveTransfer.raw xs
  let rule := NativeSoftBodyLiveTransfer.rule cap
  let done_ := NativeSoftBodyLiveTransfer.finish s.world i region active.donor
  let mid : State n m := ⟨done_.world,active.detached.state⟩
  change Sources F (NativeSoftBodyFusedIntake.install owners headers rows mid i).state.world.donors
  rw [sameWorld]
  have down : HeapThresholdReport.Downward rule := by
    cases h : cap.closed
    · simpa [rule,NativeSoftBodyLiveTransfer.rule,h] using HeapThresholdDrain.open_cut cap.endpoint
    · simpa [rule,NativeSoftBodyLiveTransfer.rule,h] using HeapThresholdDrain.closed_cut cap.endpoint
  have origin : local_=HeapDonorOccurrence.run bin.count bin.donor rule bin.marks stream := by
    unfold local_ active NativeSoftBodyMatchedInbox.receive
    rw [NativeSoftBodyMatchedDonor.received]
    let start := NativeSoftBodyLiveTransfer.start s.world i cap region test
    let target := NativeSoftBodyLiveTransfer.target s.world i region
    change NativeSoftBodyOpenOccurrence.expire (NativeSoftBodyLiveTransfer.feed target start xs).local_=_
    rw [(NativeSoftBodyLiveTransfer.feed_spec target start xs).1]
    exact NativeSoftBodyOpenOccurrence.matched bin rule stream
  have source := batch F bin (good.world.bank.local_ i) (past i) rule down stream written
  intro j x z key
  let fresh := {bin with donor:=local_.final.donor,marks:=local_.final.marks,count:=bin.count-local_.released.length}
  change ((NativeDonorBank.set s.world.donors.bins i fresh).get j).donor.key.get x=some z at key
  rw [read_set] at key
  by_cases isHere : j=i
  · rw [if_pos isHere] at key
    change local_.final.donor.key.get x=some z at key
    rw [origin] at key
    exact source x z key
  · exact past j x z (by simpa only [if_neg isHere] using key)

variable {T A : Type} (addr : Addressing T n) (ports : ClosedPhysicalRoot.Ports A T)

theorem observed [DecidableEq T] (s : State n m) (d : Directory n m) (ok : Sound d.rows s) (store : Storage n ℝ≥0)
    (traced : Sources (Quoted ports addr store) s.world.donors) (inbox : NativeSoftBodyPending.Bank n b)
    (body : Fin b) (test : Fin n→ℝ→Bool) (x : Fin n) (z : ℝ)
    (issued : (x,z)∈NativeSoftBodyLiveTransfer.raw (NativeSoftBodyExpiryGate.quotes addr ports inbox body store test)) :
    Sources (Quoted ports addr store) (NativeSoftBodyFusedRoster.submit d s x z).state.world.donors :=
  submitted _ d s ok.good traced x z (NativeSoftBodyExpiryGate.observed addr ports inbox body store test x z issued)

end UndirectedSSSP.NativeSoftBodyDonorSources
