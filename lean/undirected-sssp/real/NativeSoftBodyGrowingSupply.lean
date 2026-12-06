import NativeSoftBodyGrowingService

/-! Each physical donor operation can append new inbox notifications.
Before the scalar transaction it preserves any invariant closed under this
one operation, including earlier-root coverage of pending raw prices. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingSupply
open scoped NNReal
open NativeSoftBodyFrontierTransaction (Carry)
open NativeSoftBodyGrowingDelivery (Shared note)
open NativeSoftBodyOnlineOwner (Target Vote)
open NativeSoftBodyGrowingAt (Bank)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyGrowingInput (State)
open NativeDonorBank (Bin)
open NativeCuts (Cut)
open IndexedPassiveRetirement (Addressing Storage)
open ClosedPhysicalRoot (Ports)
variable (owner : Fin n→Option (Fin b)) (P : Carry n b→Prop) (noted : ∀s,P s → ∀x,P (note owner s x))

include noted in
theorem deliver (s : Shared n m b) (t : Target) (v : Vote n) (ok : P s.carry) :
    P (NativeSoftBodyGrowingDelivery.deliver owner s t v).carry := by
  unfold NativeSoftBodyGrowingDelivery.deliver
  dsimp only
  split
  · exact noted _ ok _
  · exact ok

include noted in
theorem receive (s : Shared n m b) (t : Target) (test : Fin n→ℝ→Bool) (item : Option (Fin n × ℝ)) (ok : P s.carry) :
    P (NativeSoftBodyGrowingDelivery.receive owner s t test item).carry := by
  cases item with
  | none => exact ok
  | some pair => exact NativeSoftBodyGrowingDelivery.dispatch_carry owner P noted s ok t pair.1 pair.2 (test pair.1 pair.2)

include noted in
theorem opening (s : Shared n m b) (bin : Bin n ℝ) (cut : Cut ℝ) (region : NativeOwnerLedger.Interval)
    (test : Fin n→ℝ→Bool) (ok : P s.carry) : P (NativeSoftBodyGrowingDelivery.opening owner s bin cut region test).2.2.carry := by
  let t := (NativeSoftBodyInterleavedOwners.reserve s.owners bin.parent region).1
  let action := fun (w : Shared n m b) (x : Fin n) => NativeSoftBodyGrowingDelivery.receive owner w t test ((bin.donor.key.get x).map (fun z=>(x,z)))
  have iter (xs : List (Fin n)) (w : Shared n m b) (ready : P w.carry) : P (xs.foldl action w).carry := by
    induction xs generalizing w with
    | nil => exact ready
    | cons x xs ih => exact ih _ (receive owner P noted w t test _ ready)
  let seeded := {s with
    owners := (NativeSoftBodyInterleavedOwners.reserve s.owners bin.parent region).2
    children := NativeSoftBodyChildInbox.reserve s.children}
  exact iter _ seeded ok

include noted in
theorem offered (s : Shared n m b) (ok : P s.carry) (t : Target) (group : Fin m)
    (c : NativeSoftBodyGrowingLifecycle.Cursor n ℝ) (x : Fin n) (v : ℝ) (compare : DecidableLE ℝ)
    (src : NativeSoftBodyEulerQueries.Index) (slots : Vector Nat n) (frame : NativeSoftBodyLiveTransfer.Test) :
    P (NativeSoftBodyGrowingDelivery.offer owner s t group c x v compare src slots frame).2.1.carry := by
  unfold NativeSoftBodyGrowingDelivery.offer
  dsimp only
  split
  · exact ok
  · split
    · split
      · exact receive owner P noted _ _ _ _ ok
      · exact ok
    · split
      · split
        · exact receive owner P noted _ _ _ _ ok
        · exact ok
      · exact ok

variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g} (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n p.width) (cursor : WarmCursor.Cursor)

include noted in
theorem intake (at_ : At v p physical) (s : State n p.width b) (ok : P s.bank.shared.carry) (x : Fin n) (z : ℝ) :
    P (NativeSoftBodyGrowingInput.offer owner compare src owners headers dir cursor at_ s x z).state.bank.shared.carry := by
  let bank := {s.bank with work:=s.bank.work+2}
  cases choice : (s.bank.shared.owners.position.get x).orElse (fun _ => dir.membership.get x) with
  | none => simpa only [NativeSoftBodyGrowingInput.offer,choice] using ok
  | some i =>
    cases held : s.bank.active.get i with
    | none =>
      simp only [NativeSoftBodyGrowingInput.offer,choice,held,NativeSoftBodyGrowingInput.resting_carry]
      exact ok
    | some a =>
      simp only [NativeSoftBodyGrowingInput.offer,choice,held]
      exact offered owner P noted bank.shared ok a.target i a.local_ x z compare src dir.donor.slots _

include noted in
theorem fed (addr : Addressing T n) (ports : Ports A T) (at_ : At v p physical)
    (raw : Storage n ℝ≥0) (s : State n p.width b) (ok : P s.bank.shared.carry) (xs : List (Fin n)) :
    P (NativeSoftBodyGrowingHook.feed addr owner compare src owners headers dir cursor ports at_ raw s xs).state.bank.shared.carry := by
  induction xs generalizing s with
  | nil => exact ok
  | cons x xs ih =>
    cases read : raw.raw.get x with
    | none => simpa only [NativeSoftBodyGrowingHook.feed,read] using ih s ok
    | some z =>
      let edit := NativeSoftBodyGrowingInput.offer owner compare src owners headers dir cursor at_ s x (ports.adjust (addr.decode x) z)
      simpa only [NativeSoftBodyGrowingHook.feed,read] using
        ih edit.state (intake owner P noted compare src owners headers dir cursor at_ s ok x _)

include noted in
theorem action (at_ : At v p physical) (s : Bank n p.width b) (ok : P s.shared.carry)
    (answer : NativeWarmHook.Decision p.width) :
    P (NativeSoftBodyGrowingAt.perform owner compare src owners dir at_ s answer).shared.carry := by
  cases answer with
  | stop => exact ok
  | update act => exact ok
  | release i cap =>
    cases free : s.active.get i with
    | some session => simpa only [NativeSoftBodyGrowingAt.perform,free] using ok
    | none =>
      simp only [NativeSoftBodyGrowingAt.perform,free]
      exact opening owner P noted s.shared (s.base.get i) cap (dir.donor.ranges.get i) _ ok

include noted in
theorem polled (at_ : At v p physical) (fuel : Nat) (s : Bank n p.width b) (ok : P s.shared.carry) :
    P (NativeSoftBodyGrowingPoll.loop v p physical owner compare src owners dir at_ fuel s).bank.shared.carry := by
  induction fuel generalizing s with
  | zero => exact ok
  | succ k ih =>
    let choice := NativeSoftBodyGrowingAt.decision src owners at_ dir s.master
    by_cases yes : NativeSoftBodyMasterDrain.enabled s.master.store choice=true
    · simpa only [NativeSoftBodyGrowingPoll.loop,show NativeSoftBodyMasterDrain.enabled s.master.store
        (NativeSoftBodyGrowingAt.decision src owners at_ dir s.master)=true from yes,ite_true] using
        ih _ (action owner P noted compare src owners dir at_ s ok choice)
    · simpa only [NativeSoftBodyGrowingPoll.loop,show ¬NativeSoftBodyMasterDrain.enabled s.master.store
        (NativeSoftBodyGrowingAt.decision src owners at_ dir s.master)=true from yes,Bool.false_eq_true,ite_false] using ok

theorem closed (d : Directory n m) (s : State n m b) (xs : List (Fin m)) :
    (NativeSoftBodyGrowingRestore.closeList owners headers d cursor s xs).bank.shared=s.bank.shared := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => exact (ih _).trans (NativeSoftBodyGrowingRestore.closed owners headers d cursor s i).2.1

end UndirectedSSSP.NativeSoftBodyGrowingSupply
