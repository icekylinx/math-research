import NativeWarmHook
import HeapThresholdDrain

/-! A nonmatching group is swept at a single native frame lookup. Every
reported member is already ready at its own true LCA, including when the
observer leaves the heavy spine below the group's branching node. -/

noncomputable section
namespace UndirectedSSSP.NativeOtherGroups

open NativeCuts (Cut)
open NativeCutPatches (Index Path Visit)
open NativeFrameRun (Located Snapshot)
open NativeGroupCuts (Group hanging)
open NativeWarmPaths (Spine)
open MarkTree (Site)
open NativePassiveDeltas (admitted)
open HandledHeap (Queue liveSet)
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

/-- Membership in the hanging child itself; its sibling shares the same
parent frame but has a different dispatch when queried inside that child. -/
def member : {g : MarkTree.Tree ℝ} → Group g → Site g → Prop
  | _,.first,.left _ | _,.last,.right _ => True
  | _,.first,.right _ | _,.last,.left _ => False
  | _,.left a,.left x | _,.right a,.right x => member a x
  | _,.left _,.right _ | _,.right _,.left _ => False

theorem registered {g : MarkTree.Tree ℝ} (p : Spine g) (x : Site g) (group : Group g)
    (h : hanging p x=some group) : member group x := by
  induction p with
  | leaf => cases x; contradiction
  | left p ih =>
    cases x with
    | left x =>
      obtain ⟨a,old,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih _ _ old
    | right _ => obtain rfl := Option.some.inj h; trivial
  | right p ih =>
    cases x with
    | left _ => obtain rfl := Option.some.inj h; trivial
    | right x =>
      obtain ⟨a,old,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih _ _ old

/-- At a nonmatching observer every member's true cut equals exactly the
common dispatch, even for a shallower group currently on the stack. -/
theorem outside {g : MarkTree.Tree ℝ} (group : Group g) (path : Path g) (x : Site g)
    (belongs : member group x) (other : ¬member group path.site) :
    group.dispatch path=path.cuts x := by
  induction group with
  | first | last =>
    cases x <;> cases path <;> first | rfl | contradiction
  | left a ih =>
    cases x with
    | right => contradiction
    | left x =>
      cases path with
      | left _ _ _ p => exact ih p x belongs other
      | right => rfl
  | right a ih =>
    cases x with
    | left => contradiction
    | right x =>
      cases path with
      | left => rfl
      | right _ _ _ p => exact ih p x belongs other

/-- Use the group's cached representative for the frame query, regardless of
which resident has the least adjusted price. The meter adds the single group
lookup to the genuine threshold report and Fibonacci deletion work. -/
def sweep (compare : DecidableLE ℝ) (oracle : NativeClockLCA.Index g) (snap : Snapshot)
    (desc : NativeWarmHook.Descriptor) (P : Nat) (q : Queue n ℝ) : HeapThresholdDrain.Result n ℝ :=
  match NativeGroupLookup.lookup oracle snap desc.box desc.sample with
  | none => ⟨[],q,1⟩
  | some frame =>
    let out := HeapThresholdDrain.drain P q (admitted compare frame.cut)
    {out with work := out.work+1}

theorem swept (compare : DecidableLE ℝ) (idx : Index g) (p : Spine g) (group : Group g)
    (sample : Site g) (tracked : hanging p sample=some group) {v : Visit g} {snap : Snapshot}
    {prior : Array NativeCutTable.Face} (actual : Located 0 prior snap v) (other : ¬member group v.path.site)
    (target : Fin n → Site g) (q : Queue n ℝ) (valid : Invariant q) (cert : Certified q.forest)
    (members : ∀ i k, q.key.get i=some k → member group (target i))
    (P : Nat) (bound : (liveSet q.forest).card≤P) :
    let out := sweep compare (NativeClockLCA.prepare g) snap
      ⟨NativeGroupLookup.box group idx 0,NativeClockLCA.offset sample⟩ P q
    out.handles.Nodup ∧
      (∀ i, i∈out.handles ↔ ∃ k, q.key.get i=some k ∧ (v.reading.cut (target i)).Admits k) ∧
      (∀ i k, out.queue.key.get i=some k ↔ q.key.get i=some k ∧ ¬(v.reading.cut (target i)).Admits k) ∧
      out.work+2*HeapDeleteCost.workPotential out.queue.forest≤
        2*HeapDeleteCost.workPotential q.forest+2+523*HeapThresholdDrain.price P out.handles.length := by
  let cut := group.dispatch v.path
  have down : HeapThresholdReport.Downward (admitted compare cut) := fun a b low pass =>
    (NativePassiveDeltas.admitted_iff ..).mpr (cut.downward low ((NativePassiveDeltas.admitted_iff ..).mp pass))
  have read := NativeGroupLookup.lookup_exact idx group sample (NativeGroupLookup.hanging_represents p sample group tracked) actual
  dsimp only
  unfold sweep
  rw [read]
  obtain ⟨_,_,distinct,hits,keys⟩ := HeapThresholdDrain.exact valid cert down P bound
  refine ⟨distinct,?_,?_,?_⟩
  · intro i
    rw [hits]
    apply exists_congr
    intro k
    apply and_congr_right
    intro raw
    rw [NativePassiveDeltas.admitted_iff]
    exact Iff.of_eq (congrArg (fun c : Cut ℝ => c.Admits k) (outside group v.path (target i) (members i k raw) other))
  · intro i k
    rw [keys,Option.filter_eq_some_iff]
    apply and_congr_right
    intro raw
    simp only [Bool.not_eq_true']
    have see := NativePassiveDeltas.admitted_iff compare cut k
    rw [show (v.reading.cut (target i))=cut from (outside group v.path (target i) (members i k raw) other).symm]
    cases h : admitted compare cut k <;> simp_all
  · have paid := HeapThresholdDrain.amortized valid cert down P bound
    dsimp only at paid ⊢
    dsimp only [cut] at paid
    omega

end UndirectedSSSP.NativeOtherGroups
