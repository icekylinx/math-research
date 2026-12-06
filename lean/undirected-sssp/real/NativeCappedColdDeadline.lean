import NativeCappedScopedRanks
import NativeCappedFenceExecution
import NativeColdAdmission

/-! A failed actual cold probe advances every named pending key
to the right boundary. Only the current physical interval is queried;
no lookup hypotheses are imposed outside the parent range. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedColdDeadline

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdIntervals (Range Includes Within)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeSplitBlocks (Index)
open NativeCappedFenceSweep (Bank)
open NativeCappedPartitionStep (Idle)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

theorem intersection {r : Range h} (bands : NativeColdBands.Children r m) (i j k : Fin (m+1)) (ord : i.val≤j.val)
    (x : Index h) (inside : Includes (bands.span i j ord) x) (at_ : Includes (bands.row k) x) :
    i.val≤k.val ∧ k.val≤j.val := by
  have a : (bands.row i).first.val≤x.val := inside.1
  have b : x.val≤(bands.row j).last.val := inside.2
  constructor
  · by_contra! wrong
    exact (bands.separated wrong).not_ge (a.trans at_.2)
  · by_contra! wrong
    exact (bands.separated wrong).not_ge (at_.1.trans b)

theorem region {r : Range h} (bands : NativeColdBands.Children r m) (i j : Fin (m+1)) (ord : i.val≤j.val) :
    Within r (bands.span i j ord) := ⟨(NativeCappedScopedRanks.within bands i).1,(NativeCappedScopedRanks.within bands j).2⟩

variable (slots : Handles A h) (d : Directory h m) {parent : Range h} (bands : NativeColdBands.Children parent m)
variable (indexed : ∀i,d.bounds.get i=bands.row i)

include indexed in
theorem current (f : Frame w) (i j : Fin (m+1)) (ord : i.val≤j.val) (bits : Vector Bool (m+1)) (s : State A T g h)
    (classify : ∀x a,Includes parent x → slots.names.get x=some a → ∃k,NativeColdPivot.child d x=some k ∧ Includes (d.bounds.get k) x)
    (cold : ∀k,i.val≤k.val → k.val≤j.val → bits.get k=false ∧
      ∀x a,Includes (d.bounds.get k) x → slots.names.get x=some a → s.store.machine.finished a=false)
    (future : ∀x a,Includes (bands.span i j ord) x → slots.names.get x=some a → f.slice.lower≤s.store.machine.key a) :
    NativeColdAdmission.Current slots d f (bands.span i j ord) bits s := by
  have pick (x : Index h) a (in_ : Includes (bands.span i j ord) x) (named : slots.names.get x=some a) :
      ∃k,NativeColdPivot.child d x=some k ∧ Includes (d.bounds.get k) x ∧ i.val≤k.val ∧ k.val≤j.val := by
    have sub := region bands i j ord
    obtain ⟨k,hit,which⟩ := classify x a ⟨sub.1.trans in_.1,in_.2.trans sub.2⟩ named
    exact ⟨k,hit,which,intersection bands i j k ord x in_ (indexed k ▸ which)⟩
  constructor
  · intro x a in_ name
    obtain ⟨k,_,inside,first,last⟩ := pick x a in_ name
    exact ⟨(cold k first last).2 x a inside name,future x a in_ name⟩
  · intro x a in_ name
    obtain ⟨k,hit,_,first,last⟩ := pick x a in_ name
    exact ⟨k,hit,(cold k first last).1,indexed k ▸ (NativeCappedBands.members bands i j k ord).mpr ⟨first,last⟩⟩

theorem missed [DecidableEq A] (leaders : Array (Index h)) (gaps : Children G pts m) (f : Frame w) (r : Range h)
    (bits : Vector Bool (m+1)) (s : State A T g h) (cuts : Index h → Prop)
    (live : NativeColdAdmission.Current slots d f r bits s) (bank : Bank slots s cuts) (idle : Idle cuts r)
    (failed : (NativeColdForce.step slots leaders gaps d f r bits s).pivot=none) :
    ∀x a,Includes r x → slots.names.get x=some a → ¬f.slice.rightCut.Admits (s.store.machine.key a) := by
  intro x a inside named eligible
  have due : NativeColdAdmission.Due slots f r s := ⟨x,a,inside,named,(live.pending x a inside named).2,eligible⟩
  have took := (NativeColdAdmission.exact slots d f r bits s gaps live bank.1 bank.2 idle).mpr due
  obtain ⟨p,at_⟩ := Option.isSome_iff_exists.mp took
  rw [NativeColdForce.chosen,at_] at failed;contradiction

end UndirectedSSSP.NativeCappedColdDeadline
