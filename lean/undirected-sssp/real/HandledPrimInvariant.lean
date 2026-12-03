import HandledPrim
import HeapDegreeHistory
import HeapOfferReadiness

/-! The heap invariants for actual frontier updates and extractions. -/

namespace UndirectedSSSP.HandledPrimInvariant

open TruncatedPrim (Graph Site Dart read head price)
open HandledPrim (State Agrees Ready blank offer feed pull)

variable {n m : Nat} {W : Type*} [LinearOrder W]

/-- Ordinary queue readiness and the chronological one-loss certificate
for the same physical frontier. -/
structure Good (s : State n m W) : Prop where
  queue : HeapOfferReadiness.Invariant s.queue
  history : HeapDegreeHistory.Certified s.queue.forest

theorem blank_good (n m : Nat) (W : Type*) [LinearOrder W] : Good (blank n m W) :=
  ⟨HeapOfferReadiness.blank_invariant n W,HeapDegreeHistory.empty_certified n⟩

theorem Good.ready {s : State n m W} (good : Good s) : Ready s := by
  intro x selected
  exact good.history.ready x (good.queue.minRoot x selected) good.queue.parents
    good.queue.ordered good.queue.keyLive

theorem live_card_eq_count {g : Graph n m W} {s : State n m W} (agrees : Agrees g s) :
    (HandledHeap.liveSet s.queue.forest).card = s.count := by
  have domain : HandledHeap.liveSet s.queue.forest = TruncatedPrim.domain s.darts := by
    ext x
    simp [HandledHeap.liveSet,agrees.live]
  rw [domain,agrees.count]

/-- A growth bound on the frontier count permits the same logarithmic
bucket array on every extraction within that growth. -/
theorem Good.plan_no_extra_of_count_le {g : Graph n m W} {s : State n m W} (good : Good s)
    (agrees : Agrees g s) (x : Site n) (selected : s.queue.minimum = some x)
    {B capacity : Nat} (bounded : s.count ≤ B) (enough : HeapDegreeHistory.bucketCapacity B ≤ capacity) :
    (HeapDeleteMin.plan s.queue x capacity).extra = [] :=
  good.history.plan_no_extra_of_live_le x capacity (good.queue.minRoot x selected) good.queue.parents
    good.queue.ordered good.queue.keyLive ((live_card_eq_count agrees).trans_le bounded) enough

/-- A fresh dart inserts its target handle. An improvement takes the
ordinary or cascading decrease path of the same handled queue. -/
theorem offer_good {g : Graph n m W} {s : State n m W} (agrees : Agrees g s)
    (good : Good s) (d : Dart m) : Good (offer g s d).1 := by
  let x := head g d
  cases previous : read s.darts x with
  | none =>
    have absent : x ∉ TruncatedPrim.domain s.darts := by simp [TruncatedPrim.domain_mem,previous]
    have fresh : s.queue.forest.live.get x = false := Bool.eq_false_iff.mpr (absent ∘ (agrees.live x).mp)
    unfold offer
    rw [show read s.darts (head g d) = none from previous]
    exact ⟨HeapOfferReadiness.insert_invariant good.queue x (price g d) fresh,
      good.history.insert x good.queue.parents fresh⟩
  | some old =>
    by_cases lowered : price g d < price g old
    · have live := (agrees.live x).mpr ((TruncatedPrim.domain_mem _ _).mpr ⟨old,previous⟩)
      have key : s.queue.key.get x = some (price g old) := by simp [agrees.keys,previous]
      unfold offer
      rw [show read s.darts (head g d) = some old from previous]
      simp only [ite_eq_left lowered]
      exact ⟨HeapOfferReadiness.decrease_invariant good.queue x (price g old) (price g d) live key lowered.le,
        good.history.decrease x (price g d) good.queue.parents live⟩
    · simpa [offer,show read s.darts (head g d) = some old from previous,lowered] using good

theorem feed_good {g : Graph n m W} {s : State n m W} (agrees : Agrees g s)
    (good : Good s) (ds : List (Dart m)) : Good (feed g s ds).1 := by
  induction ds generalizing s with
  | nil => exact good
  | cons d ds ih => exact ih (HandledPrim.offer_agrees agrees d) (offer_good agrees good d)

/-- The selected root's actual child promotions and degree-bucket links
preserve both invariants on the frontier returned by `pull`. -/
theorem pull_good {s next : State n m W} (good : Good s) (capacity : Nat) (d : Dart m)
    (found : pull s capacity = some (d,next)) : Good next := by
  cases selected : s.queue.minimum with
  | none => simp [pull,HeapDeleteMin.deleteMin,selected] at found
  | some x =>
    cases key : s.queue.key.get x with
    | none => simp [pull,HeapDeleteMin.deleteMin,selected,key] at found
    | some weight =>
      cases slot : read s.darts x with
      | none => simp [pull,HeapDeleteMin.deleteMin,selected,key,slot] at found
      | some dart =>
        simp only [pull,HeapDeleteMin.deleteMin,selected,key,Option.map_some,slot,Option.some.injEq,
          Prod.mk.injEq] at found
        obtain ⟨_,rfl⟩ := found
        exact ⟨HeapOfferReadiness.finish_invariant good.queue x selected capacity,
          good.history.finish x capacity (good.queue.minRoot x selected) good.queue.parents
            good.queue.ordered good.queue.keyLive⟩

/-- Resetting the touched handles leaves the old parent ranking valid, and
the child rows of untouched inactive handles were already empty. -/
theorem clear_good {g : Graph n m W} {s : State n m W} (agrees : Agrees g s)
    (good : Good s) : Good (HandledPrim.clear s) := by
  let q := (HandledPrim.clear s).queue
  have keyEmpty (v : Site n) : q.key.get v = none := (HandledPrim.clear_reads agrees v).2.1
  have inactive (v : Site n) : q.forest.live.get v = false := (HandledPrim.clear_reads agrees v).2.2
  have oldInactive (v : Site n) (untouched : v ∉ s.touched) : s.queue.forest.live.get v = false :=
    Bool.eq_false_iff.mpr (fun live => untouched (agrees.logged v ((agrees.live v).mp live)))
  obtain ⟨oldRows⟩ := good.queue.rows
  have oldEmpty (v : Site n) (untouched : v ∉ s.touched) : oldRows.row (some v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w member
    obtain ⟨live,parent⟩ := (oldRows.owns _ _).mp member
    exact Bool.noConfusion ((oldInactive v untouched).symm.trans (good.queue.parents.liveParent w v live parent))
  have childHead (v : Site n) : q.forest.firstChild.get v = none := by
    have field := (HandledPrim.clear_topology s v).2.1
    change (HandledPrim.clear s).queue.forest.firstChild.get v = none
    rw [field]
    by_cases touched : v ∈ s.touched
    · simp [touched]
    · have oldRead := (oldRows.reads (some v) (none,none) (by simp [oldEmpty v touched,HeapReadiness.gaps])).1
      simpa [touched,HeapReadiness.forward,HeapReadiness.rowHead] using oldRead
  have degreeZero (v : Site n) : q.forest.degree.get v = 0 := by
    have field := (HandledPrim.clear_topology s v).2.2
    change (HandledPrim.clear s).queue.forest.degree.get v = 0
    rw [field]
    by_cases touched : v ∈ s.touched
    · simp [touched]
    · simpa [touched,oldEmpty v touched] using oldRows.degree v
  let rows : HeapReadiness.Rows q.forest := by
    refine ⟨fun _ => [],by simp,?_,?_,degreeZero⟩
    · intro label x
      simp [inactive]
    · intro label e seen
      have empty : e = (none,none) := by simpa [HeapReadiness.gaps] using seen
      subst e
      refine ⟨?_,by simp⟩
      cases label with
      | none => rfl
      | some v => exact childHead v
  obtain ⟨rank,bound,older⟩ := good.queue.parents.ranking
  have parents : HandledHeap.Parents q.forest := by
    refine ⟨?_,⟨rank,bound,?_⟩⟩
    · intro x y live _
      rw [inactive x] at live
      contradiction
    · intro x y parent
      have field := (HandledPrim.clear_topology s x).1
      change (HandledPrim.clear s).queue.forest.parent.get x = some y at parent
      rw [field] at parent
      split at parent
      · contradiction
      · exact older x y parent
  have heap : HeapOfferReadiness.Invariant q := by
    refine ⟨⟨rows⟩,parents,?_,?_,?_,?_⟩
    · intro x y u v _ key _
      rw [keyEmpty x] at key
      contradiction
    · intro x
      simp [inactive,keyEmpty]
    · exact keyEmpty
    · intro x minimum
      change none = some x at minimum
      contradiction
  refine ⟨heap,⟨rows,⟨⟨fun _ => [],?_,by simp⟩⟩⟩⟩
  intro p i fits
  simp [HeapDegreeHistory.children,rows] at fits

end UndirectedSSSP.HandledPrimInvariant
