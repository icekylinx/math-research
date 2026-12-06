import NativeSoftBodyGrowingTransaction
import NativeSoftBodyCountedMaster
import NativeSoftBodyFusedOccurrence
import NativeSoftBodyExpiryDonors

/-! Derive a growing occurrence from a real physical master selection. The same
leaf register supplies the selected upper cut and every finer release vote. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingAt
open scoped NNReal
open NativeSoftBodyGrowingDelivery (Shared)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyCountedMaster (Counted)
open NativeSoftBodyFusedRoster (Directory)
open NativeDonorBank (Bin Local)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}

def frame (directory : Array Nat) (a : At v p physical) : NativeSoftBodyLiveTransfer.Test :=
  ⟨directory,(NativeSoftBodyFusedTraversal.terminal a.slot a.window.hi).frames,a.address.ordinal⟩

def decision (src : NativeSoftBodyEulerQueries.Index) (directory : Array Nat) (a : At v p physical)
    (roster : Directory n p.width) (master : Counted p.width) :=
  let f := frame directory a
  NativeSoftBodyFusedMaster.inspect src f.directory f.frames f.whereAt a.event.key a.address.hook master.store roster.groups

theorem actual (src : NativeSoftBodyActiveFrames.Source g) (a : At v p physical) (compare : DecidableLE ℝ)
    (slots : Vector Nat n) (x : Fin n) (site : Site g) (address : slots.get x=NativeClockLCA.offset site) (value : ℝ) :
    let f := frame (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) a
    NativeSoftBodyLiveTransfer.Test.admits compare src.index slots f x value=true ↔
      ((NativeCappedPatchedPaths.leaf a.slot.pos a.window.hi).cuts site).Admits value := by
  let path := NativeCappedPatchedPaths.leaf a.slot.pos a.window.hi
  have place : a.address.ordinal=NativeClockLCA.offset path.site := a.address.located.trans
    (congrArg NativeClockLCA.offset (a.belongs.trans (NativeCappedPatchedPaths.leaf_site a.slot.pos a.window.hi).symm))
  have live := NativeSoftBodyFusedTraversal.observed a.slot a.fit a.space a.window.hi
  simpa only [frame,NativeSoftBodyLiveTransfer.Test.admits,address,place] using
    NativeSoftBodyFusedDonor.fine_exact compare src physical path _ live site value

structure Session (n : Nat) where
  target : NativeSoftBodyOnlineOwner.Target
  local_ : NativeSoftBodyGrowingLifecycle.Cursor n ℝ

structure Bank (n m b : Nat) where
  base : Vector (Bin n ℝ) m
  active : Vector (Option (Session n)) m
  shared : Shared n m b
  master : Counted m
  work : Nat
  installs : Nat

def start (tree : MarkTree.Tree ℝ) (ticket : Fin n → Site tree) (base m : Nat)
    (carry : NativeSoftBodyFrontierTransaction.Carry n b) : Bank n m b :=
  let world := (NativeSoftBodyFusedIntake.initial tree ticket base m).world
  ⟨world.donors.bins,Vector.replicate m none,
    ⟨NativeSoftBodyInterleavedOwners.initial world,carry,[],0,
      NativeSoftBodyChildInbox.initial (NativeCutPatches.index tree) ticket base⟩,NativeSoftBodyCountedMaster.empty m,0,0⟩

theorem started (tree : MarkTree.Tree ℝ) (ticket : Fin n → Site tree) (base m : Nat)
    (carry : NativeSoftBodyFrontierTransaction.Carry n b) :
    let s := start tree ticket base m carry
    (∀i,Local (s.base.get i)) ∧ NativeSoftBodyCountedMaster.Ready s.master ∧
      (∀i,s.active.get i=none) ∧ s.shared.carry=carry :=
  ⟨(NativeSoftBodyFusedIntake.started tree ticket base m).1.world.bank.local_,
    NativeSoftBodyCountedMaster.initial m,by simp [start,Vector.get],rfl⟩

variable (body : Fin n→Option (Fin b)) (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
    (directory : Array Nat) (roster : Directory n p.width)

def perform (a : At v p physical) (s : Bank n p.width b) (answer : NativeWarmHook.Decision p.width) : Bank n p.width b :=
  match answer with
  | .stop => {s with work:=s.work+1}
  | .update action =>
    let out := NativeSoftBodyCountedMaster.step s.master action
    {s with master:=out.state,work:=s.work+1+out.work,installs:=s.installs+out.installs}
  | .release i cap =>
    match s.active.get i with
    | some _ => {s with work:=s.work+2}
    | none =>
      let test := NativeSoftBodyLiveTransfer.Test.admits compare src roster.donor.slots (frame directory a)
      let opened := NativeSoftBodyGrowingDelivery.opening body s.shared (s.base.get i) cap (roster.donor.ranges.get i) test
      let update := NativeSoftBodyCountedMaster.step s.master ⟨i,.detach⟩
      {s with
        shared:=opened.2.2
        active:=NativeDonorBank.set s.active i (some ⟨opened.2.1,opened.1⟩)
        master:=update.state
        work:=s.work+2+update.work
        installs:=s.installs+update.installs}

def probe (a : At v p physical) (s : Bank n p.width b) : Bank n p.width b :=
  perform body compare src directory roster a s (decision src directory a roster s.master)

theorem productive (a : At v p physical) (s : Bank n p.width b) (i : Fin p.width) (cap : Cut ℝ)
    (local_ : Local (s.base.get i))
    (synced : ∀j e,s.master.store.slots.get j=some e → NativeSoftBodyPriorityUpdates.Least (s.base.get j) e.minimum)
    (chosen : decision src directory a roster s.master=.release i cap) (free : s.active.get i=none) :
    ∃ active,(probe body compare src directory roster a s).active.get i=some active ∧
      active.local_.session.first≠[] ∧ active.target.child=s.shared.owners.counts.size := by
  let test := NativeSoftBodyLiveTransfer.Test.admits compare src roster.donor.slots (frame directory a)
  let opened := NativeSoftBodyGrowingDelivery.opening body s.shared (s.base.get i) cap (roster.donor.ranges.get i) test
  let waiting : Session n := ⟨opened.2.1,opened.1⟩
  obtain ⟨e,resident,passes⟩ := NativeSoftBodyFusedMaster.release_min _ _ _ _ _ _ _ _ i cap chosen
  obtain ⟨x,stored⟩ := (synced i e resident).1
  have down : HeapThresholdReport.Downward (NativeSoftBodyLiveTransfer.rule cap) := by
    intro u z less yes
    exact (NativeSoftBodyExpiryDonors.admitted cap u).mpr (cap.downward less ((NativeSoftBodyExpiryDonors.admitted cap z).mp yes))
  have started := HeapDonorOccurrence.start_holds local_.valid local_.cert down (s.base.get i).count local_.count.le
    (s.base.get i).marks local_.free
  have present : x∈waiting.local_.session.first := (started.2.2 x).mpr ⟨e.minimum,stored,
    (NativeSoftBodyExpiryDonors.admitted cap e.minimum).mpr passes⟩
  refine ⟨waiting,?_,fun no => ?_,rfl⟩
  · simp [probe,perform,chosen,free,NativeDonorBank.read_set,waiting,opened,test]
  · rw [no] at present
    contradiction

end UndirectedSSSP.NativeSoftBodyGrowingAt
