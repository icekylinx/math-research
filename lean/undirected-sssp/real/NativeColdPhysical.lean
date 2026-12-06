import NativeColdOffers

/-! The real calendar callback and the adjacent-range administrative
offers both maintain the same blocked index. The physical business
action runs once; its produced local rows feed both machine and bank. -/

noncomputable section
namespace UndirectedSSSP.NativeColdPhysical

open scoped NNReal
open NativeColdOffers (Handles Store Synced)
open NativeSplitBlocks (Index)
open NativeSplitInvariant (Correct)
open NativePhysicalCalendar (Addressing Sample cutsFor)
open ClosedPhysicalRoot (Book)
open OriginalOutput (Graph)
open PhysicalBusiness (GraphRows)
open MarkTree (Site)
open NativeCuts (Cut)
open NativeSchedule (Reading)
open NativeClockMachine (Frame)
open NativeGapRelease (Children)
open NativeClockGaps (Anchors)
open ProxyCalendar (Fire)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure State (A T : Type*) (tree : MarkTree.Tree ℝ) (h : Nat) where
  store : Store A (Book A T) h
  samples : List (Sample A T tree)

def physical (s : State A T tree h) : NativePhysicalCalendar.State A T tree := ⟨s.store.machine,s.samples⟩

def mount (slots : Handles A h) (s : NativePhysicalCalendar.State A T tree) : State A T tree h :=
  ⟨NativeColdOffers.start slots s.machine,s.samples⟩

theorem first (slots : Handles A h) (s : NativePhysicalCalendar.State A T tree) :
    physical (mount slots s)=s ∧ Synced slots (mount slots s).store ∧
      Correct 3 h (mount slots s).store.bank (fun _ => False) :=
  ⟨rfl,NativeColdOffers.initialized slots s.machine⟩

variable [DecidableEq A] [DecidableEq T]
variable {G : Graph V ℝ≥0 I} {points : T → V}
variable (slots : Handles A h) (loc : Addressing A T tree) (rows : GraphRows G points)

def callback (leaf : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (fire : Fire) (s : State A T tree h) :
    State A T tree h :=
  let actual := ClosedPhysicalRoot.work loc.ports rows (cutsFor loc cuts) a fire.key s.store.machine.body
  let snap := actual.1.samples.head (by simp [actual,ClosedPhysicalRoot.work])
  let reading : Reading tree := ⟨snap.1,leaf,cuts⟩
  let warm := {s.store with machine:={s.store.machine with body:=actual.1,finished:=fun b => b==a || s.store.machine.finished b}}
  ⟨actual.2.foldl (NativeColdOffers.deliver slots) warm,⟨a,reading,s.store.machine.body.physical,snap.2⟩::s.samples⟩

/-- The synchronized callback produces exactly the previous literal
physical state, including its sample, frontier-clamped keys and serial. -/
theorem executed (leaf : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (fire : Fire)
    (s : State A T tree h) {mask : Index h → Prop} (old : Synced slots s.store) (good : Correct 3 h s.store.bank mask) :
    let out := callback slots loc rows leaf a cuts fire s
    let offers := (ClosedPhysicalRoot.work loc.ports rows (cutsFor loc cuts) a fire.key s.store.machine.body).2
    physical out=NativePhysicalCalendar.act loc rows leaf a cuts fire (physical s) ∧ Synced slots out.store ∧
      Correct 3 h out.store.bank mask ∧ out.store.work≤s.store.work+8*offers.length := by
  let actual := ClosedPhysicalRoot.work loc.ports rows (cutsFor loc cuts) a fire.key s.store.machine.body
  let warm := {s.store with machine:={s.store.machine with body:=actual.1,finished:=fun b => b==a || s.store.machine.finished b}}
  have applied := NativeColdOffers.batch slots warm actual.2 (show Synced slots warm from old) (show Correct 3 h warm.bank mask from good)
  refine ⟨?_,applied.2.1,applied.2.2.1,applied.2.2.2⟩
  exact congrArg (fun m => NativePhysicalCalendar.State.mk m (callback slots loc rows leaf a cuts fire s).samples) applied.1

def messages {G : Graph V ℝ≥0 I} {points : Anchors A V} (c : Children G points m) {w : ℝ} (f : Frame w)
    (opened : Vector Bool (m+1)) (i : Fin (m+1)) (z : ℝ) :=
  (NativeGapRelease.issued c opened i).map (fun req =>
    (⟨c.anchor.get req.target,z+c.reserve.get i+req.gap.cost,f.nominal+w⟩ : WindowExhaustion.Offer A))

def release {G : Graph V ℝ≥0 I} {points : Anchors A V} (c : Children G points m) {w : ℝ} (f : Frame w)
    (opened : Vector Bool (m+1)) (i : Fin (m+1)) (z : ℝ) (s : State A T tree h) : State A T tree h :=
  {s with store:=(messages c f opened i z).foldl (NativeColdOffers.deliver slots) s.store}

omit [DecidableEq T] in
theorem registered {G : Graph V ℝ≥0 I} {points : Anchors A V} (c : Children G points m) {w : ℝ} (f : Frame w)
    (opened : Vector Bool (m+1)) (i : Fin (m+1)) (z : ℝ) (s : State A T tree h) {mask : Index h → Prop}
    (stored : Synced slots s.store) (aligned : Correct 3 h s.store.bank mask) :
    let out := release slots c f opened i z s
    let offers := messages c f opened i z
    out.store.machine=offers.foldl WindowExhaustion.update s.store.machine ∧ Synced slots out.store ∧
      Correct 3 h out.store.bank mask ∧ out.store.work≤s.store.work+8*(NativeGapRelease.issued c opened i).length := by
  have batch := NativeColdOffers.batch slots s.store (messages c f opened i z) stored aligned
  exact ⟨batch.1,batch.2.1,batch.2.2.1,by simpa [release,messages] using batch.2.2.2⟩

end UndirectedSSSP.NativeColdPhysical
