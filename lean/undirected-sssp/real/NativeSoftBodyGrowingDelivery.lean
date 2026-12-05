import NativeSoftBodyChildInbox
import NativeSoftBodyGrowingLifecycle
import NativeSoftBodyInterleavedOwners
import NativeSoftBodyFrontierTransaction

/-! Dispatch each native growing-donor release using the current shared route.
A terminal vote writes directly to the retained callback inbox. A descending
vote is put on the forwarding list after its owner word has changed. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingDelivery
open scoped NNReal
open NativeSoftBodyOnlineOwner (Target Vote)
open NativeSoftBodyInterleavedOwners (move)
open NativeSoftBodyFrontierTransaction (Carry Valid)
open NativeDonorBank (Bin Local)
open HeapDeleteCost (workPotential)
open ClosedPhysicalRoot (Book)

structure Shared (n m b : Nat) where
  owners : NativeSoftBodyInterleavedOwners.State n m
  carry : Carry n b
  forward : List (Fin n)
  checks : Nat
  children : NativeSoftBodyChildInbox.State n

variable (body : Fin n → Option (Fin b))

def note (c : Carry n b) (x : Fin n) : Carry n b :=
  {c with inbox:=NativeSoftBodyPending.offer body c.inbox x,arrivals:=c.arrivals+1}

theorem noted {T A : Type} [DecidableEq T] (addr : IndexedPassiveRetirement.Addressing T n)
    (home : Fin n → Nat) (degree : T → Nat) (book : Book A T) (c : Carry n b)
    (ok : Valid addr body home degree book c) (x : Fin n) :
    Valid addr body home degree book (note body c x) := by
  obtain ⟨good,read⟩ := NativeSoftBodyPending.offered body c.inbox ok.base.2.1 x
  have paid := NativeSoftBodyPending.offer_work body c.inbox x
  have past := ok.base.2.2
  refine {ok with base:=⟨ok.base.1,good,?_⟩,covers:=?_}
  · change NativeSoftBodyPending.volume (NativeSoftBodyPending.offer body c.inbox x)+c.drained≤c.arrivals+1
    omega
  · intro t j owner live v price
    rcases ok.covers t j owner live v price with old | waiting
    · exact .inl ((read _ _).mpr (.inr old))
    · exact .inr waiting

def deliver (s : Shared n m b) (t : Target) (vote : Vote n) : Shared n m b :=
  let next := move s.owners t vote
  if (next.routes.get vote.1).ready then
    {s with owners:=next,carry:=note body s.carry vote.1,checks:=s.checks+1}
  else {s with owners:=next,forward:=vote.1::s.forward,checks:=s.checks+1}

def dispatch (s : Shared n m b) (t : Target) (x : Fin n) (z : ℝ) (vote : Bool) : Shared n m b :=
  let old := s.owners.routes.get x
  if old.ready || old.owner != t.parent then
    {s with children:=NativeSoftBodyChildInbox.reject s.children x z,checks:=s.checks+1}
  else
    let out := deliver body s t (x,vote)
    if (out.owners.routes.get x).ready then out
    else {out with children:=NativeSoftBodyChildInbox.place s.children t x z}

def receive (s : Shared n m b) (t : Target) (test : Fin n → ℝ → Bool)
    (receipt : Option (Fin n × ℝ)) : Shared n m b :=
  match receipt with
  | none => s
  | some (x,v) => dispatch body s t x v (test x v)

theorem dispatch_carry (P : NativeSoftBodyFrontierTransaction.Carry n b→Prop)
    (noted_ : ∀s,P s→∀x,P (note body s x)) (s : Shared n m b) (ok : P s.carry)
    (t : Target) (x : Fin n) (z : ℝ) (vote : Bool) : P (dispatch body s t x z vote).carry := by
  unfold dispatch
  dsimp only
  split
  · exact ok
  · let out := deliver body s t (x,vote)
    have yes : P out.carry := by
      unfold out deliver
      dsimp only
      split
      · exact noted_ _ ok _
      · exact ok
    split <;> exact yes

theorem delivered (s : Shared n m b) (t : Target) (v : Vote n) :
    let next := deliver body s t v
    next.owners=move s.owners t v ∧ next.checks=s.checks+1 ∧
    (if (next.owners.routes.get v.1).ready then next.carry=note body s.carry v.1 ∧ next.forward=s.forward
     else next.forward=v.1::s.forward ∧ next.carry=s.carry) := by
  by_cases branch : ((move s.owners t v).routes.get v.1).ready = true <;>
    simp [deliver,branch]

theorem received {T A : Type} [DecidableEq T] (addr : IndexedPassiveRetirement.Addressing T n)
    (home : Fin n → Nat) (degree : T → Nat) (book : Book A T) (s : Shared n m b)
    (ok : Valid addr body home degree book s.carry) (t : Target) (test : Fin n→ℝ→Bool)
    (receipt : Option (Fin n × ℝ)) :
    Valid addr body home degree book (receive body s t test receipt).carry := by
  cases receipt with
  | none => exact ok
  | some pair =>
    exact dispatch_carry body (Valid addr body home degree book) (noted body addr home degree book)
      s ok t pair.1 pair.2 (test pair.1 pair.2)

def opening (s : Shared n m b) (bin : Bin n ℝ) (cut : NativeCuts.Cut ℝ)
    (region : NativeOwnerLedger.Interval) (test : Fin n→ℝ→Bool) :=
  let (t,owners) := NativeSoftBodyInterleavedOwners.reserve s.owners bin.parent region
  let cursor := NativeSoftBodyGrowingLifecycle.start bin (NativeSoftBodyLiveTransfer.rule cut)
  let shared := cursor.session.first.foldl (fun w x =>
    receive body w t test ((bin.donor.key.get x).map (fun z => (x,z))))
    {s with owners:=owners,children:=NativeSoftBodyChildInbox.reserve s.children}
  (cursor,t,shared)

def lower (s : Shared n m b) (t : Target) (cursor : NativeSoftBodyGrowingLifecycle.Cursor n ℝ)
    (x : Fin n) (v : ℝ) (test : Fin n → ℝ → Bool) :=
  let out := NativeSoftBodyGrowingLifecycle.lower cursor x v
  (out.state,receive body s t test out.move)

def admit (s : Shared n m b) (t : Target) (cursor : NativeSoftBodyGrowingLifecycle.Cursor n ℝ)
    (x : Fin n) (v : ℝ) (test : Fin n → ℝ → Bool) :=
  let out := NativeSoftBodyGrowingLifecycle.arrive cursor x v
  (out.state,receive body s t test out.move)

def offer (s : Shared n m b) (t : Target) (group : Fin m)
    (cursor : NativeSoftBodyGrowingLifecycle.Cursor n ℝ) (x : Fin n) (v : ℝ)
    (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
    (slots : Vector Nat n) (frame : NativeSoftBodyLiveTransfer.Test) :=
  let test := NativeSoftBodyLiveTransfer.Test.admits compare src slots frame
  let w := {s with checks:=s.checks+1}
  let route := s.owners.routes.get x
  if route.ready || route.owner != t.parent then (cursor,w,some (x,v))
  else match s.owners.position.get x with
    | some i => if i=group then
        let out := lower body w t cursor x v test
        (out.1,out.2,none)
      else (cursor,w,some (x,v))
    | none =>
      if route.remaining.head?=some t.region ∧ cursor.session.opened.donor.key.get x=none then
        let out := NativeSoftBodyGrowingLifecycle.arrive cursor x v
        match out.move with
        | some receipt => (out.state,receive body w t test (some receipt),none)
        | none => (out.state,{w with owners:={w.owners with
            position:=NativeDonorBank.set w.owners.position x (some group)}},none)
      else (cursor,w,some (x,v))

end UndirectedSSSP.NativeSoftBodyGrowingDelivery
