import NativeSoftBodyDonorJournal

/-! Close a physical matched occurrence once. Its actual transfer list
goes to the retained inbox while its remaining minimum is reinstalled
in the warm master from the saved header. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMatchedInbox
open scoped NNReal
open NativeCuts (Cut)
open NativeSoftBodyFusedLedger (Sound Receipt Bill)
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeSoftBodyMatchedDonor (Pending)
open NativeSoftBodyLiveTransfer (Offer)
open NativeOwnerLedger (Interval Hook)
open NativeSoftBodyDonorJournal (handles)
open IndexedPassiveRetirement (Addressing Storage)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Result (n m b : Nat) where
  donor : NativeSoftBodyMatchedDonor.Result n m
  hooks : List (Hook n)
  inbox : NativeSoftBodyPending.Bank n b

variable {T A : Type} (addr : Addressing T n) (owner : Fin n→Option (Fin b))
variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (rows : Vector GroupRow m)

def close (s : State n m) (i : Fin m) (region : Interval) (p : Pending n m) (inbox : NativeSoftBodyPending.Bank n b) :
    Result n m b :=
  let done_ := NativeSoftBodyLiveTransfer.finish s.world i region p.donor
  let installed := NativeSoftBodyFusedIntake.install owners headers rows ⟨done_.world,p.detached.state⟩ i
  let prior : Bill := {work:=done_.work+p.detached.work+1,probes:=1,offers:=p.donor.raw,
    released:=done_.released,restored:=done_.restore}
  let last : NativeSoftBodyMatchedDonor.Result n m :=
    ⟨installed.state,prior.add {work:=installed.work,openings:=1,installs:=installed.installs}⟩
  ⟨last,done_.hooks,NativeSoftBodyDonorJournal.deliver addr owner done_.hooks inbox⟩

theorem same (s : State n m) (i : Fin m) (region : Interval) (p : Pending n m)
    (inbox : NativeSoftBodyPending.Bank n b) :
    (close addr owner owners headers rows s i region p inbox).donor=
      NativeSoftBodyMatchedDonor.close owners headers rows s i region p := rfl

def receive (s : State n m) (i : Fin m) (c : Cut ℝ) (region : Interval) (test : Fin n→ℝ→Bool)
    (stream : List (Offer n)) :=
  NativeSoftBodyMatchedDonor.receive (NativeSoftBodyLiveTransfer.target s.world i region)
    (NativeSoftBodyMatchedDonor.open_ s i c region test) stream

theorem names (s : State n m) (i : Fin m) (c : Cut ℝ) (region : Interval) (test : Fin n→ℝ→Bool)
    (stream : List (Offer n)) (inbox : NativeSoftBodyPending.Bank n b) :
    let out := close addr owner owners headers rows s i region (receive s i c region test stream) inbox
    handles out.hooks=NativeSoftBodyExpiryGate.retired s i c region test stream ∧
      (handles out.hooks).length=out.donor.bill.released := by
  simp [close,NativeSoftBodyLiveTransfer.finish,NativeSoftBodyLiveTransfer.target,NativeSoftBodyOnlineOwner.Target.hook,
    handles,NativeSoftBodyExpiryGate.retired,receive,NativeSoftBodyFusedLedger.Bill.add]

theorem due (s : State n m) (good : NativeBodyDonors.Good s.world) (i : Fin m) (c : Cut ℝ)
    (region : Interval) (test : Fin n→ℝ→Bool) (stream : List (Offer n)) (x : Fin n) :
    x∈NativeSoftBodyExpiryGate.retired s i c region test stream ↔
      NativeSoftBodyExpiryCoverage.Due (s.world.donors.bins.get i) c (NativeSoftBodyLiveTransfer.raw stream) x := by
  unfold NativeSoftBodyExpiryGate.retired
  rw [NativeSoftBodyMatchedDonor.received]
  let initial := NativeSoftBodyLiveTransfer.start s.world i c region test
  let target := NativeSoftBodyLiveTransfer.target s.world i region
  have physical := (NativeSoftBodyLiveTransfer.feed_spec target initial stream).1
  change x∈(NativeSoftBodyOpenOccurrence.expire (NativeSoftBodyLiveTransfer.feed target initial stream).local_).released ↔ _
  rw [physical]
  exact NativeSoftBodyExpiryCoverage.exact_batch _ (good.bank.local_ i) c _ x

theorem checked (s : State n m) (ok : Sound rows s) (i : Fin m) (c : Cut ℝ) (region : Interval)
    (test : Fin n→ℝ→Bool) (stream : List (Offer n)) (inbox : NativeSoftBodyPending.Bank n b)
    (good : NativeSoftBodyPending.Good owner inbox) :
    let out := close addr owner owners headers rows s i region (receive s i c region test stream) inbox
    Sound rows out.donor.state ∧ Receipt s out.donor.state out.donor.bill ∧ NativeSoftBodyPending.Good owner out.inbox ∧
      NativeSoftBodyPending.volume out.inbox≤NativeSoftBodyPending.volume inbox+out.donor.bill.released ∧
      ∀t j,owner (addr.slot t)=some j →
        NativeSoftBodyExpiryCoverage.Due (s.world.donors.bins.get i) c (NativeSoftBodyLiveTransfer.raw stream) (addr.slot t) →
        addr.slot t∈out.inbox.pending.get j := by
  let active := receive s i c region test stream
  let out := close addr owner owners headers rows s i region active inbox
  obtain ⟨valid,cost⟩ := NativeSoftBodyMatchedDonor.paid owners headers rows s ok i c region test stream
  obtain ⟨actual,measured⟩ := names addr owner owners headers rows s i c region test stream inbox
  have send := NativeSoftBodyDonorJournal.delivered addr owner out.hooks inbox good
  have debit : NativeSoftBodyPending.volume out.inbox≤NativeSoftBodyPending.volume inbox+(handles out.hooks).length := send.2.1
  change (handles out.hooks).length=out.donor.bill.released at measured
  rw [measured] at debit
  refine ⟨valid,cost,send.1,debit,?_⟩
  intro t j belongs accepted
  apply send.2.2 t j belongs
  rw [show handles out.hooks=_ from actual]
  exact (due s ok.good.world i c region test stream _).mpr accepted

variable [DecidableEq T] {full : MarkTree.Tree ℝ} (loc : NativePhysicalCalendar.Addressing A T full)

theorem eligible (a : NativePhysicalCalendar.Sample A T full) (s : State n m) (ok : Sound rows s)
    (i : Fin m) (cap : Cut ℝ) (region : Interval) (test : Fin n→ℝ→Bool) (stream : List (Offer n))
    (store : Storage n ℝ≥0)
    (sources : NativeSoftBodyExpiryKeys.Sources (NativeSoftBodyExpiryKeys.Quoted loc.ports addr store) s.world.donors)
    (offers : NativeSoftBodyExpiryGate.Witnessed addr loc.ports store stream) (inbox : NativeSoftBodyPending.Bank n b)
    (good : NativeSoftBodyPending.Good owner inbox) (t : T) (j : Fin b) (belongs : owner (addr.slot t)=some j)
    (charged : NativeSoftBodyExpiryCoverage.Due (s.world.donors.bins.get i) cap (NativeSoftBodyLiveTransfer.raw stream) (addr.slot t))
    (home : loc.ports.ticketRoot t≤loc.ports.root)
    (ended : NativeSoftBodyExpiryGate.Ended a cap (loc.address (loc.ports.ticket t))) (alive : (store.view addr).done t=none) :
    let out := close addr owner owners headers rows s i region (receive s i cap region test stream) inbox
    addr.slot t∈out.inbox.pending.get j ∧ ∃z,NativeSoftBodyHeapClosure.price addr
      (RawRetirement.InCut (NativeSoftBodyExpiryGate.event loc a)) store t=some z := by
  have observed := checked addr owner owners headers rows s ok i cap region test stream inbox good
  have found := (due s ok.good.world i cap region test stream (addr.slot t)).mpr charged
  exact ⟨observed.2.2.2.2 t j belongs charged,NativeSoftBodyExpiryGate.pending addr loc a s ok.good.world store sources
    i cap region test stream offers t found home ended alive⟩

end UndirectedSSSP.NativeSoftBodyMatchedInbox
