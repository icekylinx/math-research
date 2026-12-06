import NativeCappedExteriorFloor
import NativeCappedColdDeadline
import NativeCappedTimelyReceipt
import NativeCappedRangeState

/-! Sweep invariants indexed by the next physical child ordinal. The
stored price of an already visited child is past the right endpoint.
Every other pending price is at least the current lower endpoint. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedBandFrontier

open scoped NNReal
open NativeCappedFrontierFloor (Above)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockMachine (Frame)
open NativeColdOrder (Acc Service)
open NativeColdIntervals (Range Includes)
open NativeColdPivot (Directory)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open NativeCappedFenceSweep (Bank)
open NativeCappedPartitionStep (Idle)
open NativeCappedEffects (Band)
open NativeCappedResidency (Cold)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {parent : Range h}
variable (owns : Fin (m+1) → A → Prop) (f : Frame w)

def boundary (n : Nat) (i : Fin (m+1)) : ℝ := if i.val<n then f.slice.rightCut.endpoint else f.slice.lower

def Frontier (n : Nat) (s : State A T full h) := ∀i a,owns i a → Above a (boundary f n i) s

theorem payment (inside : f.slice.lower≤f.slice.rightCut.endpoint) (n : Nat) (i : Fin (m+1)) : boundary f n i≤f.nominal+w := by
  have hi : f.slice.rightCut.endpoint≤f.nominal+w := by
    rw [show f.slice=NativeLocalCursor.cell f.active f.nominal f.lo f.hi from rfl,NativeCappedContacts.upper]
    exact min_le_left ..
  unfold boundary;split
  · exact hi
  · exact inside.trans hi

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts m) (d : Directory h m)
variable (bands : NativeColdBands.Children parent m) (indexed : ∀i,d.bounds.get i=bands.row i)
variable (directory : ∀x a,Includes parent x → slots.names.get x=some a →
  ∃i,NativeColdPivot.child d x=some i ∧ Includes (d.bounds.get i) x)
variable (owned : ∀i a,owns i a ↔ ∃x,Includes (d.bounds.get i) x ∧ slots.names.get x=some a)

theorem paid (inside : f.slice.lower≤f.slice.rightCut.endpoint) (r : Range h) (bits : Vector Bool (m+1)) (s : State A T full h)
    (n : Nat) (start : Frontier owns f n s) :
    Frontier owns f n (NativeColdForce.step slots leaders c d f r bits s).physical := by
  intro j a here
  exact NativeCappedFrontierFloor.step slots c d f a (boundary f n j) leaders r bits s (start j a here) (fun _ _ => payment f inside n j)

include indexed directory owned in
theorem missed (inside : f.slice.lower≤f.slice.rightCut.endpoint) (i j : Fin (m+1)) (ord : i.val≤j.val)
    (a : Acc A T full h m M) (mask : Index h → Prop) (bank : Bank slots a.state mask)
    (idle : Idle mask (bands.span i j ord)) (cold : ∀x,Band i j x → Cold owns x a) (old : Frontier owns f i.val a.state)
    (none_ : (NativeColdForce.step slots leaders c d f (bands.span i j ord) a.opened a.state).pivot=none) :
    Frontier owns f (j.val+1) (NativeColdForce.step slots leaders c d f (bands.span i j ord) a.opened a.state).physical := by
  let r := bands.span i j ord
  have live := NativeCappedColdDeadline.current slots d bands indexed f i j ord a.opened a.state directory
    (fun k left right => ⟨(cold k ⟨left,right⟩).1,fun x v where_ name => (cold k ⟨left,right⟩).2 v ((owned k v).mpr ⟨x,where_,name⟩)⟩) (by
      intro x v where_ name
      have covers := NativeCappedColdDeadline.region bands i j ord
      obtain ⟨k,_,member⟩ := directory x v ⟨covers.1.trans where_.1,where_.2.trans covers.2⟩ name
      have bounds := NativeCappedColdDeadline.intersection bands i j k ord x where_ (indexed k ▸ member)
      have named := (owned k v).mpr ⟨x,member,name⟩
      simpa only [boundary,ite_eq_right (not_lt.mpr bounds.1)] using old k v named ((cold k bounds).2 v named))
  apply paid owns f slots leaders c d inside _ _ _ _
  intro k v own
  by_cases there : Band i j k
  · obtain ⟨x,member,name⟩ := (owned k v).mp own
    have inc : Includes r x := by
      have closed := (NativeCappedBands.members bands i j k ord).mpr there
      rw [indexed] at member
      exact ⟨closed.1.trans member.1,member.2.trans closed.2⟩
    have miss := NativeCappedColdDeadline.missed slots d leaders c f r a.opened a.state mask live bank idle none_ x v inc name
    rw [boundary,ite_eq_left (Nat.lt_succ_of_le there.2)];exact fun _ => NativeCappedTimelyReceipt.beyond _ _ miss
  · have iff_ : k.val<j.val+1 ↔ k.val<i.val := by unfold Band at there;omega
    simpa only [boundary,iff_] using old k v own

omit [DecidableEq A] in
theorem next (i : Fin (m+1)) (s t : State A T full h) (before : Frontier owns f i.val s)
    (service : ∀a,owns i a → Above a f.slice.rightCut.endpoint t)
    (exterior : ∀j,j≠i → ∀a,owns j a → Above a (boundary f i.val j) s → Above a (boundary f i.val j) t) :
    Frontier owns f (i.val+1) t := by
  intro j a here
  by_cases same : j=i
  · subst j;simpa [boundary] using service a here
  · have iff_ : j.val<i.val+1 ↔ j.val<i.val := by
      have ne := fun e => same (Fin.ext e);omega
    simpa only [boundary,iff_] using exterior j same a here (before j a here)

end UndirectedSSSP.NativeCappedBandFrontier
