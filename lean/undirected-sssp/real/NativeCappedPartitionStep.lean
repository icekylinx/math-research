import NativeCappedKeyDrops

/-! The mask of the global split--findmin bank follows each actual
normal or cap-forced pivot. A missed probe leaves all fences intact.
A successful probe gives three live ranges and preserves every
disjoint resident range throughout the directory and offer updates. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedPartitionStep

open scoped NNReal
open NativeColdPhysical (State)
open NativeColdOffers (Handles Synced)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeColdPivot (Directory Pivot mask)
open NativeColdIntervals (Range Within)
open NativeSplitBlocks (Index)
open NativeSplitInvariant (Correct)
open NativeSplitScopes (Span)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (gaps : Children G pts m) (d : Directory h m) (f : Frame w)

theorem formed (r : Range h) (bits : Vector Bool (m+1)) (s : State A T g h) {cuts : Index h → Prop}
    (sync : Synced slots s.store) (prior : Correct 3 h s.store.bank cuts) :
    let out := NativeColdForce.step slots leaders gaps d f r bits s
    Synced slots out.physical.store ∧ Correct 3 h out.physical.store.bank (mask cuts d out.pivot) := by
  let first := NativeColdPivot.step slots gaps d f r bits s
  have regular := NativeColdPivot.formed slots gaps d f r bits s sync prior
  cases picked : first.pivot with
  | some p =>
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r bits s).pivot=some p from picked]
    refine ⟨regular.1,?_⟩
    change Correct 3 h first.physical.store.bank (mask cuts d (some p))
    rw [←picked];exact regular.2
  | none =>
    have stable : Correct 3 h first.physical.store.bank cuts := by
      have old := regular.2
      change Correct 3 h first.physical.store.bank (mask cuts d first.pivot) at old
      rwa [picked] at old
    have saved := regular.1
    simp only [NativeColdForce.step,show (NativeColdPivot.step slots gaps d f r bits s).pivot=none from picked]
    split
    · cases chosen : NativeColdForce.next slots leaders d f r bits s with
      | none => exact ⟨saved,stable⟩
      | some p =>
        let paid := NativeColdProgram.fee (NativeColdProgram.fee first.physical 1) 8
        let child := d.bounds.get p.index
        let isolated := NativeColdIntervals.isolate paid.store child
        let start := {paid with store:=isolated}
        obtain ⟨ok,ready⟩ := NativeColdIntervals.actual (s:=paid.store) saved stable child
        have done_ := NativeColdPhysical.registered slots gaps f bits p.index p.key start ok ready
        exact ⟨done_.2.1,done_.2.2.1⟩
    · exact ⟨saved,stable⟩

def Apart (r u : Range h) := r.last.val<u.first.val ∨ u.last.val<r.first.val
def Idle (cuts : Index h → Prop) (r : Range h) := Span cuts r.first r.last

theorem inner {r u small : Range h} (sep : Apart r u) (inside : Within u small) : Apart r small := by
  rcases sep with left|right
  · exact .inl (left.trans_le inside.1)
  · exact .inr (inside.2.trans_lt right)

theorem leftApart (r child : Range h) (lt : r.first.val<child.first.val) : Apart (NativeColdIntervals.left r child lt) child := by
  left;change child.first.val-1<child.first.val;omega

theorem rightApart (r child : Range h) (lt : child.last.val<r.last.val) : Apart child (NativeColdIntervals.right r child lt) := by
  left;exact Nat.lt_succ_self _

theorem elsewhere (r : Range h) (bits : Vector Bool (m+1)) (s : State A T g h) (cuts : Index h → Prop)
    (other : Range h) (apart : Apart other r) (old : Idle cuts other) :
    Idle (mask cuts d (NativeColdForce.step slots leaders gaps d f r bits s).pivot) other := by
  cases choose : (NativeColdForce.step slots leaders gaps d f r bits s).pivot with
  | none => exact old
  | some p =>
    exact NativeColdIntervals.outside other (d.bounds.get p.index) old
      (inner apart (NativeColdForce.position slots leaders gaps d f r bits s choose))

theorem pieces (r : Range h) (bits : Vector Bool (m+1)) (s : State A T g h) {cuts : Index h → Prop}
    (p : Pivot A h m) (used : (NativeColdForce.step slots leaders gaps d f r bits s).pivot=some p) (live : Idle cuts r) :
    let child := d.bounds.get p.index
    let next := NativeColdIntervals.after cuts child
    Idle next child ∧ (∀lt,Idle next (NativeColdIntervals.left r child lt)) ∧
      (∀lt,Idle next (NativeColdIntervals.right r child lt)) := by
  have fit := NativeColdForce.position slots leaders gaps d f r bits s used
  exact ⟨NativeColdIntervals.pivot _ _ live fit,NativeColdIntervals.before _ _ live fit,NativeColdIntervals.later _ _ live fit⟩

end UndirectedSSSP.NativeCappedPartitionStep
