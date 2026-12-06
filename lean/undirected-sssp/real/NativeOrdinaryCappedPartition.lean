import NativeCappedWaitingFrame

/-! Track the disjoint surviving child intervals of an exterior frame
independently of any local symbol retirement. The open bit distinguishes
a pending interval from a running or returned child. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCappedPartition
open NativeColdIntervals (Range)
open NativeColdOrder (Item Service Acc)
open NativeColdOffers (Handles)
open NativeColdPhysical (State)
open NativeClockMachine (Frame)
open NativeGapRelease (Children bank)
open NativeClockGaps (Anchors)
open NativeCappedWaitingPotential (total atCap)
open NativeCappedWaitingScan (Drop)
open NativeCappedFinalRoster (Piece raw Isolated)
open NativeCappedSpatial (MemoOK)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {k h : Nat} {A T V I M : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone k)
local notation "blank" => (fun _ : Fin (k+1) => fun _ : A => False)
local notation "any_" => (fun _ : Fin (k+1) => fun _ : M => fun _ : A→Bool => True)

def Partition (bits : Vector Bool (k+1)) (items : List (Item M h k)) :=
  NativeCappedCheckpoint.Stored bands blank any_ bits items (fun _ => false)

omit [DecidableEq A] in
theorem initial : Partition (A:=A) (M:=M) bands (Vector.replicate (k+1) false) [.cold zone] :=
  NativeCappedCheckpoint.fresh bands blank any_ _ (fun _ _ h => h.elim)

variable (slots : Handles A h) (leaders : Array (Index h)) (c : Children G pts k)
  (d : NativeColdPivot.Directory h k) (indexed : ∀i,d.bounds.get i=bands.row i) (f : Frame w)
  (serve : Service A T g h k M)
local notation "frame" => NativeCappedSweep.frame (NativeColdForce.step slots leaders c d f) d serve

omit [DecidableEq A] in
private theorem current (items : List (Item M h k)) (bits : Vector Bool (k+1)) (s : State A T g h)
    (shape : Partition (A:=A) bands bits items) : NativeCappedCheckpoint.Stored bands blank any_ bits items s.store.machine.finished :=
  NativeCappedCheckpoint.localStore bands blank any_ (fun _ _ _ _ _ _ => trivial) (fun _ _ h => h.elim) shape

include indexed in
theorem kept (items : List (Item M h k)) (bits : Vector Bool (k+1)) (s : State A T g h)
    (shape : Partition (A:=A) bands bits items) : Partition (A:=A) bands (frame items bits s).1.opened (frame items bits s).2 := by
  obtain ⟨xs,encoded,stored⟩ := current bands items bits s shape
  let a : Acc A T g h k M := ⟨s,bits,[],0,0,0,0⟩
  have prior : NativeCappedSavedRoster.Valid blank any_ xs a := fun i => (NativeCappedCheckpoint.same blank any_ i _ a).mp (stored i)
  have returned (i : Fin (k+1)) (m : M) (s : State A T g h) : NativeCappedResidency.Returned blank any_ i s (serve.visit i m s) := by
    refine ⟨fun _ _ _ h => h.elim,?_⟩
    cases (serve.visit i m s).2 <;> first | exact fun _ h => h.elim | trivial
  obtain ⟨ys,wed,good⟩ := NativeCappedFrameState.frame bands slots leaders c d indexed f blank any_ any_
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) serve (fun p _ s _ => returned _ _ s)
    (fun i m s _ => returned i m s) xs bits s prior
  rw [←encoded] at wed good
  apply NativeCappedCheckpoint.localStore bands blank any_ (fun _ _ _ _ _ _ => trivial) (fun _ _ h => h.elim)
  exact ⟨ys,wed,fun i => (NativeCappedCheckpoint.same blank any_ i _ _).mpr (good i)⟩

include indexed in
theorem scan_budget (items : List (Item M h k)) (bits : Vector Bool (k+1)) (s : State A T g h)
    (shape : Partition (A:=A) bands bits items) (decreases : ∀i m st,Drop st (serve.visit i m st).1)
    (started : ∀i,s.store.machine.reached (c.anchor.get i)≤f.nominal+w) :
    let o := frame items bits s
    total bands c (atCap f o.1.state) w f.nominal o.2+bank c w o.1.opened≤total bands c (atCap f s) w f.nominal items+bank c w bits := by
  obtain ⟨xs,encoded,stored⟩ := current bands items bits s shape
  let a : Acc A T g h k M := ⟨s,bits,[],0,0,0,0⟩
  have prior : NativeCappedSavedRoster.Valid blank any_ xs a := fun i => (NativeCappedCheckpoint.same blank any_ i _ a).mp (stored i)
  have one := NativeCappedSavedRoster.one prior
  have apart := NativeCappedSavedRoster.exclusive xs (fun i => NativeCappedSavedRoster.length _ (prior i))
  have paid := NativeCappedWaitingFrame.sweep bands c f slots leaders d indexed serve decreases xs a apart (by
    intro p mem i inside
    cases p with
    | cold l r ord => exact (one _ mem i inside).1
    | hot => contradiction) started
  rw [←encoded] at paid
  dsimp only
  change total bands c _ w f.nominal (frame items bits s).1.reverse.reverse+_≤_
  rw [NativeCappedWaitingPotential.reverse]
  change total bands c _ w f.nominal _+_≤NativeCappedWaitingScan.balance bands c f a+_ at paid
  simpa only [NativeCappedSweep.frame,NativeCappedWaitingScan.balance,a,total,List.map_nil,List.sum_nil,zero_add,add_comm] using paid

end UndirectedSSSP.NativeOrdinaryCappedPartition
