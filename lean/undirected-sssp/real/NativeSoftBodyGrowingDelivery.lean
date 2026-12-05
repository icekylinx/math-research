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

def receive (s : Shared n m b) (t : Target) (test : Fin n → ℝ → Bool)
    (receipt : Option (Fin n × ℝ)) : Shared n m b :=
  match receipt with
  | none => s
  | some (x,v) => deliver body s t (x,test x v)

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
    obtain ⟨x,v⟩ := pair
    by_cases branch : ((move s.owners t (x,test x v)).routes.get x).ready = true
    · simpa only [receive,deliver,branch,if_true] using noted body addr home degree book s.carry ok x
    · simpa only [receive,deliver,if_neg branch] using ok

def opening (s : Shared n m b) (bin : Bin n ℝ) (cut : NativeCuts.Cut ℝ)
    (region : NativeOwnerLedger.Interval) (test : Fin n→ℝ→Bool) :=
  let (t,owners) := NativeSoftBodyInterleavedOwners.reserve s.owners bin.parent region
  let cursor := NativeSoftBodyGrowingLifecycle.start bin (NativeSoftBodyLiveTransfer.rule cut)
  let shared := cursor.session.first.foldl (fun w x =>
    let vote := (x,(bin.donor.key.get x).any (test x))
    deliver body w t vote) {s with owners:=owners}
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
