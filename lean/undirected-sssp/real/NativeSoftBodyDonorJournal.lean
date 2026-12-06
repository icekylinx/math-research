import NativeSoftBodyFusedRun
import NativeSoftBodyExpiryGate
import NativeSoftBodyFrontierTransaction

/-! Pass actual numbered pending prices to the handled donors, run one
physical master observation, and deliver the handles returned by its
transfers to the retained inbox. Every such arrival is counted by the
same donor occurrence that removed it. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeSoftBodyDonorJournal
open scoped NNReal
open NativeWarmPaths (Spine)
open NativeColdGeometry (View)
open NativeSoftBodyFusedRun (Event)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory prepare)
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedLedger (Sound Receipt)
open NativeOwnerLedger (Hook)
open IndexedPassiveRetirement (Addressing Storage)
open MarkTree (Site)

def handles (hs : List (Hook n)) : List (Fin n) := hs.flatMap (·.handles)

theorem handles_append (a b : List (Hook n)) : handles (a++b)=handles a++handles b :=
  by simp [handles]

variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (p : Spine v.tree)
variable (src : NativeSoftBodyActiveFrames.Source g) (physical : View A none g) (compare : DecidableLE ℝ)

private theorem applied (index : NativeSoftBodyEulerQueries.Index) (owners : Array Nat)
    (faces : Array NativeCutTable.Face) (at_ : Nat) (page : NativeSoftBodyFusedDonor.Page n m)
    (s : State n m) (d : NativeWarmHook.Decision m) :
    let out := NativeSoftBodyFusedDonor.apply compare index owners faces at_ page s d
    (handles out.hooks).length=out.released := by
  cases d with
  | stop => rfl
  | update _ => rfl
  | release i cut =>
    simp [NativeSoftBodyFusedDonor.apply,NativeSoftBodyFusedDonor.sweep,NativeBodyDonors.step,
      NativeOwnerLedger.fromDonor,handles]

private theorem polled (owners : Array Nat) (dir : Directory n p.width) (a : At v p physical)
    (fuel : Nat) (s : State n p.width) :
    let out := NativeSoftBodyMasterDrain.loop v p src physical compare owners dir a fuel s
    (handles out.hooks).length=out.bill.released := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    let decision := NativeSoftBodyMasterDrain.poll v p src physical owners dir a s
    let first := NativeSoftBodyFusedDonor.apply compare src.index owners
      (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames a.address.ordinal dir.donor s decision
    let next := NativeSoftBodyMasterDrain.loop v p src physical compare owners dir a fuel first.state
    by_cases go : NativeSoftBodyMasterDrain.enabled s.master decision=true
    · have step := applied compare src.index owners (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
        a.address.ordinal dir.donor s decision
      change (handles first.hooks).length=first.released at step
      have tail : (handles next.hooks).length=next.bill.released := ih first.state
      have proceed : NativeSoftBodyMasterDrain.enabled s.master (NativeSoftBodyMasterDrain.poll v p src physical owners dir a s)=true := go
      simp only [NativeSoftBodyMasterDrain.loop,proceed,ite_true]
      change (handles (first.hooks++next.hooks)).length=first.released+next.bill.released
      rw [handles_append,List.length_append,step,tail]
    · have stop : ¬NativeSoftBodyMasterDrain.enabled s.master (NativeSoftBodyMasterDrain.poll v p src physical owners dir a s)=true := go
      simp only [NativeSoftBodyMasterDrain.loop,stop,ite_false]
      rfl

theorem event (owners : Array Nat) (dir : Directory n p.width) (s : State n p.width) (e : Event v n p physical) :
    let out := NativeSoftBodyFusedRun.step v p src physical compare dir owners s e
    (handles out.hooks).length=out.bill.released := by
  cases e with
  | offer => rfl
  | install => rfl
  | probe a => exact polled v p src physical compare owners dir a _ s

theorem journal (owners : Array Nat) (dir : Directory n p.width) (s : State n p.width) (es : List (Event v n p physical)) :
    let out := NativeSoftBodyFusedRun.run v p src physical compare dir owners s es
    (handles out.hooks).length=out.bill.released := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    let first := NativeSoftBodyFusedRun.step v p src physical compare dir owners s e
    let next := NativeSoftBodyFusedRun.run v p src physical compare dir owners first.state es
    change (handles (first.hooks++next.hooks)).length=first.bill.released+next.bill.released
    rw [handles_append,List.length_append,event v p src physical compare owners dir s e,ih first.state]

def feed (quotes : List (NativeSoftBodyLiveTransfer.Offer n)) (a : At v p physical) : List (Event v n p physical) :=
  quotes.foldr (fun x rest => .offer x.ticket x.price::rest) [.probe a]

theorem observations (quotes : List (NativeSoftBodyLiveTransfer.Offer n)) (a : At v p physical) :
    NativeSoftBodyFusedRun.observations v p physical (feed v p physical quotes a)=1 := by
  induction quotes with
  | nil => rfl
  | cons x xs ih => simpa only [feed,List.foldr_cons,NativeSoftBodyFusedRun.observations,List.map_cons,
      List.sum_cons,NativeSoftBodyFusedRun.probes,Nat.zero_add] using ih

variable {T : Type} (addr : Addressing T n) (ports : ClosedPhysicalRoot.Ports A T)
variable (owner : Fin n→Option (Fin b))

def observe (owners : Array Nat) (dir : Directory n p.width) (s : State n p.width)
    (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (store : Storage n ℝ≥0) (a : At v p physical)
    (slots : Vector Nat n) :=
  let frames := (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
  let test := fun x price => NativeSoftBodyFusedDonor.fine compare src.index owners frames a.address.ordinal (slots.get x) price
  let quotes := NativeSoftBodyExpiryGate.quotes addr ports inbox body store test
  NativeSoftBodyFusedRun.run v p src physical compare dir owners s (feed v p physical quotes a)

def deliver (hs : List (Hook n)) (inbox : NativeSoftBodyPending.Bank n b) :=
  NativeSoftBodyNotifications.collect addr owner ((handles hs).map addr.decode) inbox

theorem delivered (hs : List (Hook n)) (inbox : NativeSoftBodyPending.Bank n b)
    (good : NativeSoftBodyPending.Good owner inbox) :
    NativeSoftBodyPending.Good owner (deliver addr owner hs inbox) ∧
    NativeSoftBodyPending.volume (deliver addr owner hs inbox)≤NativeSoftBodyPending.volume inbox+(handles hs).length ∧
    ∀t j,owner (addr.slot t)=some j → addr.slot t∈handles hs → addr.slot t∈(deliver addr owner hs inbox).pending.get j := by
  obtain ⟨ok,bill,stored⟩ := NativeSoftBodyNotifications.collected addr owner ((handles hs).map addr.decode) inbox good
  refine ⟨ok,by simpa only [deliver,List.length_map] using bill,?_⟩
  intro t j assigned sent
  apply (stored _ _).mpr
  exact .inr ⟨⟨t,List.mem_map.mpr ⟨addr.slot t,sent,addr.decode_slot t⟩,rfl⟩,assigned⟩

theorem observed (tickets : Vector (Site v.tree) n) (base : Nat) (s : State n p.width)
    (ok : Sound (prepare v p tickets base).rows s)
    (inbox : NativeSoftBodyPending.Bank n b) (good : NativeSoftBodyPending.Good owner inbox)
    (body : Fin b) (store : Storage n ℝ≥0) (a : At v p physical) :
    let d := prepare v p tickets base
    let owners := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
    let out := observe v p src physical compare addr ports owners d s inbox body store a d.donor.slots
    Sound d.rows out.state ∧ Receipt s out.state out.bill ∧ (handles out.hooks).length=out.bill.released ∧
    out.bill.probes+NativeWarmCharges.balance out.state.master≤NativeWarmCharges.balance s.master+1+3*out.bill.installs ∧
    NativeSoftBodyPending.volume (deliver addr owner out.hooks inbox)≤NativeSoftBodyPending.volume inbox+out.bill.released := by
  let d := prepare v p tickets base
  let owners := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
  let frames := (NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames
  let test := fun x price => NativeSoftBodyFusedDonor.fine compare src.index owners frames a.address.ordinal (d.donor.slots.get x) price
  let qs := NativeSoftBodyExpiryGate.quotes addr ports inbox body store test
  let es := feed v p physical qs a
  let out := NativeSoftBodyFusedRun.run v p src physical compare d owners s es
  obtain ⟨sound,paid⟩ := NativeSoftBodyFusedRun.all v p tickets base src physical compare s ok es
  have polls := NativeSoftBodyFusedRun.observed v p tickets base src physical compare s ok es
  have moves := journal v p src physical compare owners d s es
  have bill := (delivered addr owner out.hooks inbox good).2.1
  change (handles out.hooks).length=out.bill.released at moves
  have exactly : NativeSoftBodyFusedRun.observations v p physical es=1 := observations v p physical qs a
  rw [exactly] at polls
  rw [moves] at bill
  exact ⟨sound,paid,moves,polls,bill⟩

end UndirectedSSSP.NativeSoftBodyDonorJournal
