import NativeSoftBodyLiveTransfer
import NativeSoftBodyFusedOccurrence

/-! Positive master probes suspend their donor. While its proxy is detached,
late qualifying decreases immediately update the real owner records. At
expiry the native header and the actual remaining minimum rebuild its proxy. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMatchedDonor
open NativeSoftBodyFusedDonor (State Good Synced potential)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeSoftBodyFusedLedger (Bill Sound Receipt)
open NativeSoftBodyLiveTransfer (Active Offer)
open NativeOwnerLedger (Interval)
open NativeWarmCharges (energy)
open NativeCuts (Cut)

structure Pending (n m : Nat) where
  donor : Active n m
  detached : NativeWarmCharges.Result m

def open_ (s : State n m) (i : Fin m) (cut : Cut ℝ) (region : Interval) (ready : Fin n → ℝ → Bool) :
    Pending n m :=
  ⟨NativeSoftBodyLiveTransfer.start s.world i cut region ready,NativeWarmCharges.step m s.master ⟨i,.detach⟩⟩

def offer (target : NativeSoftBodyOnlineOwner.Target) (p : Pending n m) (v : Offer n) :
    Pending n m × Option (NativeSoftBodyOnlineOwner.Vote n) :=
  let sent := NativeSoftBodyLiveTransfer.lower target p.donor v.ticket v.price v.check
  (⟨sent.state,p.detached⟩,sent.moved)

def receive (target : NativeSoftBodyOnlineOwner.Target) (p : Pending n m) : List (Offer n) → Pending n m
  | [] => p
  | v::vs => receive target (offer target p v).1 vs

theorem received (target : NativeSoftBodyOnlineOwner.Target) (p : Pending n m) (vs : List (Offer n)) :
    receive target p vs=⟨NativeSoftBodyLiveTransfer.feed target p.donor vs,p.detached⟩ := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih => exact ih _

structure Result (n m : Nat) where
  state : State n m
  bill : Bill

def close (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (rows : Vector GroupRow m)
    (s : State n m) (i : Fin m) (region : Interval) (p : Pending n m) : Result n m :=
  let done_ := NativeSoftBodyLiveTransfer.finish s.world i region p.donor
  let installed := NativeSoftBodyFusedIntake.install owners headers rows ⟨done_.world,p.detached.state⟩ i
  let prior : Bill := {work:=done_.work+p.detached.work+1,probes:=1,offers:=p.donor.raw,released:=done_.released,restored:=done_.restore}
  ⟨installed.state,prior.add {work:=installed.work,openings:=1,installs:=installed.installs}⟩

private theorem detached (s : NativeWarmCharges.Store m) (good : NativeWarmCharges.Good s) (i : Fin m) :
    let out := NativeWarmCharges.step m s ⟨i,.detach⟩
    NativeWarmCharges.Good out.state ∧ out.work+energy m out.state≤energy m s+31 := by
  let act : NativeWarmCharges.Action m := ⟨i,.detach⟩
  have checked := NativeWarmCharges.step_paid good act m
    (by simpa using Finset.card_le_univ (HandledHeap.liveSet s.master.forest))
    (by cases h : s.slots.get i <;> trivial)
  have zero : (NativeWarmCharges.step m s act).installs=0 := by
    change (NativeWarmCharges.choose (s.slots.get i) .detach).2=0
    cases s.slots.get i <;> rfl
  simpa only [zero,Nat.mul_zero,Nat.add_zero] using checked

theorem paid (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (rows : Vector GroupRow m)
    (s : State n m) (good : Sound rows s) (i : Fin m) (cut : Cut ℝ) (region : Interval)
    (ready : Fin n → ℝ → Bool) (vs : List (Offer n)) :
    let active := receive (NativeSoftBodyLiveTransfer.target s.world i region) (open_ s i cut region ready) vs
    let out := close owners headers rows s i region active
    Sound rows out.state ∧ Receipt s out.state out.bill := by
  rw [received]
  let t := NativeSoftBodyLiveTransfer.target s.world i region
  let a := NativeSoftBodyLiveTransfer.feed t (NativeSoftBodyLiveTransfer.start s.world i cut region ready) vs
  let batch := NativeSoftBodyLiveTransfer.finish s.world i region a
  let fix := NativeWarmCharges.step m s.master ⟨i,.detach⟩
  let mid : State n m := ⟨batch.world,fix.state⟩
  have staged := NativeSoftBodyLiveTransfer.checked s.world good.good.world i cut region ready vs
  obtain ⟨valid,cost⟩ := detached s.master good.good.master i
  have shape : NativeSoftBodyFusedLayout.Layout rows mid.master :=
    NativeSoftBodyFusedLayout.change rows s.master good.layout ⟨i,.detach⟩ (by intro e eq; contradiction)
  have synced : Synced mid := by
    intro j e seen
    change (NativeDonorBank.set s.master.slots i (NativeWarmCharges.choose (s.master.slots.get i) .detach).1).get j=some e at seen
    rw [NativeDonorBank.read_set] at seen
    by_cases same : j=i
    · subst j
      cases h : s.master.slots.get i <;> simp [h,NativeWarmCharges.choose] at seen
    · change NativeSoftBodyPriorityUpdates.Least ((NativeDonorBank.set s.world.donors.bins i _).get j) e.minimum
      rw [NativeDonorBank.read_set,ite_eq_right same]
      exact good.synced _ _ (by simpa only [ite_eq_right same] using seen)
  have middle : Sound rows mid := ⟨⟨staged.valid,valid⟩,synced,shape⟩
  let billed : Bill := {work:=batch.work+fix.work+1,probes:=1,offers:=a.raw,released:=batch.released,restored:=batch.restore}
  have first : Receipt s mid billed := by
    refine ⟨⟨batch.hooks,staged.route⟩,staged.depth,?_⟩
    have bound := staged.measured
    change batch.work+NativeDonorBank.potential batch.world.donors+771*batch.restore+1294*NativeBodyDonors.treeCharge s.world≤
      NativeDonorBank.potential s.world.donors+15*1+57*a.raw+8*batch.released+1294*NativeBodyDonors.treeCharge batch.world at bound
    change fix.work+energy m fix.state≤energy m s.master+31 at cost
    change batch.work+fix.work+1+(NativeDonorBank.potential batch.world.donors+energy m fix.state)+771*batch.restore+
      1294*NativeBodyDonors.treeCharge s.world≤potential s+billed.allow m+1294*NativeBodyDonors.treeCharge batch.world
    simp only [potential,billed,Bill.allow,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
    omega
  obtain ⟨finished,last⟩ := NativeSoftBodyFusedLedger.opening owners headers rows mid middle i
  refine ⟨finished,?_⟩
  exact NativeSoftBodyFusedLedger.compose first last

end UndirectedSSSP.NativeSoftBodyMatchedDonor
