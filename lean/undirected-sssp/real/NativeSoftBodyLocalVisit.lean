import NativeSoftBodyNestedOpen
import NativeSoftBodyLocalBank
import NativeSoftBodyHomeNative

/-! A physical callback on a compact body reads the current prices from
the global store and operates on its one retained local donor bank. Only
the produced local mailbox is translated back to the global inbox. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalVisit
open scoped NNReal
open NativeSoftBodyLocalTemplates (Body)
open NativeSoftBodyLocalNumbers (Index)
open NativeSoftBodyLocalBank (one drain)
open NativeSoftBodyFrontierTransaction (Carry)
open NativeSoftBodyGrowingCallback (Resident)
open NativeSoftBodyFusedOccurrence (At)
open IndexedPassiveRetirement (Addressing)
variable {A T : Type} {g : MarkTree.Tree ℝ} {physical : NativeColdGeometry.View A none g}

structure Bank (n k m : Nat) where
  localBank : Resident k m 1
  residual : List (List (Fin n × ℝ))
  delivered : Nat

def initial (row : Body n g) (depths : List Nat) (raw : Carry n b) : Bank n row.global.size row.plan.spine.width :=
  ⟨NativeSoftBodyLocalBank.start row depths raw.storage,[],0⟩

variable (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room)
variable (row : Body n g) (idx : Index n) (addr : Addressing T n) (ports : ClosedPhysicalRoot.Ports A T)
variable (owner : Fin n→Option (Fin b)) (p : At row.plan.view row.plan.spine physical)
variable (edges : List NativeSoftBodyLightDirectory.Edge)

def run (bank : Bank n row.global.size row.plan.spine.width) (raw : Carry n b) :=
  let r := bank.localBank
  let t := row.plan
  let step := NativeSoftBodyCursorInstall.observe t.view t.spine p r.cursor
  let itinerary := NativeSoftBodyChildItinerary.onFrame edges t.bands owners p
  let stamped := NativeSoftBodyChildStack.observe one owners headers t.directory r.cursor compare itinerary p.address.exit r.state
  let staged := NativeSoftBodyChildExpiry.visit one owners headers t.directory step stamped
  fun j : Fin b =>
    let offered := NativeSoftBodyLocalBank.feed compare src owners headers row idx addr ports p step.cursor raw.storage staged (raw.inbox.pending.get j)
    let poll := NativeSoftBodyGrowingPoll.drain t.view t.spine physical one compare src owners t.directory p offered.state.bank
    let fine := NativeSoftBodyLiveTransfer.Test.admits compare src t.directory.donor.slots (NativeSoftBodyGrowingAt.frame owners p)
    let children := NativeSoftBodyNestedOpen.run one fine compare poll.bank p.address.exit itinerary
    let closed := NativeSoftBodyChildExpiry.closeList one owners headers t.directory step.cursor {offered.state with bank:=children} poll.closeNow
    let out := drain row.global.toVector owner closed raw
    let next : Resident row.global.size row.plan.spine.width 1 :=
      ⟨out.1,step.cursor,r.deferred,r.rawReads+offered.reads,r.polls+poll.probes,r.seeks+step.probes,
        r.crossings+(step.visit.limit-step.visit.previous)+(step.visit.previous-step.visit.limit)⟩
    ((⟨next,offered.residual::bank.residual,bank.delivered+out.2.2⟩ : Bank n row.global.size row.plan.spine.width),out.2.1)

def finish (bank : Bank n row.global.size row.plan.spine.width) (raw : Carry n b) :=
  let done_ := NativeSoftBodyChildFinish.expire one owners headers row.plan.directory bank.localBank
  let out := drain row.global.toVector owner done_.state raw
  ({bank with localBank:={done_ with state:=out.1},delivered:=bank.delivered+out.2.2},out.2.1)

theorem advanced (bank : Bank n row.global.size row.plan.spine.width) (raw : Carry n b) (j : Fin b)
    (P : Carry n b→Prop) (post : ∀s,P s→∀x,P (NativeSoftBodyGrowingDelivery.note owner s x)) (ok : P raw) :
    let out := run compare src owners headers row idx addr ports owner p edges bank raw j
    P out.2 ∧ out.2.arrivals+bank.delivered=raw.arrivals+out.1.delivered := by
  unfold run
  dsimp only
  generalize NativeSoftBodyChildExpiry.closeList _ _ _ _ _ _ _=closed
  have sent := NativeSoftBodyLocalBank.delivered row.global.toVector owner closed raw P post ok
  refine ⟨sent.1,?_⟩
  change (drain row.global.toVector owner closed raw).2.1.arrivals+bank.delivered=
    raw.arrivals+(bank.delivered+(drain row.global.toVector owner closed raw).2.2)
  rw [sent.2.1]
  omega

theorem finished (bank : Bank n row.global.size row.plan.spine.width) (raw : Carry n b)
    (P : Carry n b→Prop) (post : ∀s,P s→∀x,P (NativeSoftBodyGrowingDelivery.note owner s x)) (ok : P raw) :
    let out := finish owners headers row owner bank raw
    P out.2 ∧ out.2.arrivals+bank.delivered=raw.arrivals+out.1.delivered := by
  let closed := NativeSoftBodyChildFinish.expire one owners headers row.plan.directory bank.localBank
  have sent := NativeSoftBodyLocalBank.delivered row.global.toVector owner closed.state raw P post ok
  refine ⟨sent.1,?_⟩
  change (drain row.global.toVector owner closed.state raw).2.1.arrivals+bank.delivered=
    raw.arrivals+(bank.delivered+(drain row.global.toVector owner closed.state raw).2.2)
  rw [sent.2.1]
  omega

def archive (bank : Bank n row.global.size row.plan.spine.width) : NativeSoftBodyGrowingAccounts.Residual n :=
  let name := row.global.toVector.get
  let s := bank.localBank.state.bank.shared
  let lift := fun item : NativeSoftBodyChildInbox.Item row.global.size =>
    (⟨name item.ticket,item.price,item.spine,item.next⟩ : NativeSoftBodyChildInbox.Item n)
  ⟨bank.residual,s.forward.map name,s.children.queues.map (List.map lift),
    s.children.unclaimed.map (fun p => (name p.1,p.2))⟩

end UndirectedSSSP.NativeSoftBodyLocalVisit
