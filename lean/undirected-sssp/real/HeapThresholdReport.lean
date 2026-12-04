import HeapDegreeHistory
import HeapOfferReadiness

/-! Threshold reporting on a handled linking heap, using its cached minimum and physical
sibling rows. A passing node opens its child row. Each physical handle is tested at most
once. The degree tail bounds the work from the number of handles actually returned. -/

namespace UndirectedSSSP.HeapThresholdReport

open HandledHeap
open HeapReadiness (Rows)
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified)

variable {n : Nat} {W : Type*} [LinearOrder W]

/-- Either an open or a closed cut can supply this executable downward-closed test. -/
def Downward (admit : W → Bool) : Prop :=
  ∀ a b, a ≤ b → admit b = true → admit a = true

def passes (q : Queue n W) (admit : W → Bool) (x : Site n) : Bool :=
  (q.key.get x).any admit

structure Report (n : Nat) where
  handles : List (Site n)
  tests : Nat

/-- The frontier consists solely of physical roots or children of a passing handle.
Stopping on an empty frontier avoids a scan through vacant depth levels. -/
def scan (q : Queue n W) (admit : W → Bool) : Nat → List (Site n) → Report n
  | 0, _ => ⟨[], 0⟩
  | _+1, [] => ⟨[], 0⟩
  | fuel+1, x :: xs =>
    let layer := x :: xs
    let hit := layer.filter (passes q admit)
    let tail := scan q admit fuel (hit.flatMap (readChildren q.forest))
    ⟨hit ++ tail.handles, layer.length + tail.tests⟩

def roots (q : Queue n W) : List (Site n) := readRow q.forest q.forest.firstRoot n

def report (q : Queue n W) (admit : W → Bool) : Report n :=
  if q.minimum.any (passes q admit) then
    let found := scan q admit n (roots q)
    ⟨found.handles, 1 + found.tests⟩
  else ⟨[], 1⟩

omit [LinearOrder W] in
private theorem scan_nil (q : Queue n W) (admit : W → Bool) (fuel : Nat) :
    scan q admit fuel [] = ⟨[], 0⟩ := by cases fuel <;> rfl

omit [LinearOrder W] in
private theorem scan_step (q : Queue n W) (admit : W → Bool) (fuel : Nat) (layer : List (Site n)) :
    scan q admit (fuel+1) layer =
      let hit := layer.filter (passes q admit)
      let tail := scan q admit fuel (hit.flatMap (readChildren q.forest))
      ⟨hit ++ tail.handles, layer.length + tail.tests⟩ := by
  cases layer with
  | nil => simp [scan_nil]
  | cons x xs => rfl

private def parentDepth (h : Forest n) : Nat → Site n → Nat
  | 0, _ => 0
  | fuel+1, x =>
    match h.parent.get x with
    | none => 0
    | some p => parentDepth h fuel p + 1

private structure Levels (h : Forest n) where
  depth : Site n → Nat
  small : ∀ x, depth x < n
  root : ∀ x, h.parent.get x = none → depth x = 0
  child : ∀ x p, h.parent.get x = some p → depth x = depth p + 1

private theorem has_levels {h : Forest n} (parents : Parents h) : Nonempty (Levels h) := by
  obtain ⟨height, small, edge⟩ := parents.ranking
  have bound (fuel : Nat) (x : Site n) : parentDepth h fuel x ≤ height x := by
    induction fuel generalizing x with
    | zero => exact Nat.zero_le _
    | succ fuel ih =>
      cases parent : h.parent.get x with
      | none => simp [parentDepth, parent]
      | some p =>
        have earlier := edge x p parent
        have lower := ih p
        simp only [parentDepth, parent]
        omega
  have stable (f g : Nat) (x : Site n) (left : height x < f) (right : height x < g) :
      parentDepth h f x = parentDepth h g x := by
    induction f generalizing g x with
    | zero => omega
    | succ f ih =>
      cases g with
      | zero => omega
      | succ g =>
        cases parent : h.parent.get x with
        | none => simp [parentDepth, parent]
        | some p =>
          have earlier := edge x p parent
          simp only [parentDepth, parent]
          rw [ih g p (by omega) (by omega)]
  refine ⟨⟨parentDepth h n, fun x => lt_of_le_of_lt (bound n x) (small x), ?_, ?_⟩⟩
  · intro x root
    rw [stable n (n+1) x (small x) (by have := small x; omega)]
    simp [parentDepth, root]
  · intro x p parent
    rw [stable n (n+1) x (small x) (by have := small x; omega)]
    simp [parentDepth, parent]

omit [LinearOrder W] in
private theorem passes_iff (q : Queue n W) (admit : W → Bool) (x : Site n) :
    passes q admit x = true ↔ ∃ k, q.key.get x = some k ∧ admit k = true := by
  cases found : q.key.get x <;> simp [passes, found]

private theorem pass_parent {q : Queue n W} (valid : Invariant q) {admit : W → Bool}
    (down : Downward admit) {x p : Site n} (edge : q.forest.parent.get x = some p)
    (passed : passes q admit x = true) : passes q admit p = true := by
  obtain ⟨k, key, ok⟩ := (passes_iff q admit x).mp passed
  have live := valid.parents.liveParent x p ((valid.keyLive x).mpr ⟨k,key⟩) edge
  obtain ⟨v, parentKey⟩ := (valid.keyLive p).mp live
  exact (passes_iff q admit p).mpr ⟨v, parentKey, down v k (valid.ordered x p k v edge key parentKey) ok⟩

private structure Layer (q : Queue n W) (admit : W → Bool) (L : Levels q.forest)
    (d : Nat) (xs : List (Site n)) : Prop where
  unique : xs.Nodup
  depth : ∀ x ∈ xs, L.depth x = d
  covers : ∀ x, L.depth x = d → passes q admit x = true → x ∈ xs

private theorem roots_layer {q : Queue n W} (valid : Invariant q) (r : Rows q.forest)
    (admit : W → Bool) (L : Levels q.forest) : Layer q admit L 0 (roots q) := by
  rw [roots, r.read_roots]
  refine ⟨r.unique none, fun x member => L.root x ((r.owns none x).mp member).2, ?_⟩
  intro x zero passed
  obtain ⟨k, key, _⟩ := (passes_iff q admit x).mp passed
  refine (r.owns none x).mpr ⟨(valid.keyLive x).mpr ⟨k,key⟩, ?_⟩
  cases parent : q.forest.parent.get x with
  | none => rfl
  | some p =>
    have := L.child x p parent
    omega

private theorem next_layer {q : Queue n W} (valid : Invariant q) (r : Rows q.forest) {admit : W → Bool}
    (down : Downward admit) {L : Levels q.forest} {d : Nat} {xs : List (Site n)}
    (current : Layer q admit L d xs) :
    Layer q admit L (d+1) ((xs.filter (passes q admit)).flatMap (readChildren q.forest)) := by
  have row (p x : Site n) : x ∈ readChildren q.forest p ↔
      q.forest.live.get x = true ∧ q.forest.parent.get x = some p := by
    rw [r.read_children]; exact r.owns _ _
  refine ⟨?_, ?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => r.read_children x ▸ r.unique (some x), ?_⟩
    apply (current.unique.filter (passes q admit)).imp
    intro a b different x left right
    exact different (Option.some.inj (((row a x).mp left).2.symm.trans ((row b x).mp right).2))
  · intro x member
    obtain ⟨p, inHit, inRow⟩ := List.mem_flatMap.mp member
    rw [L.child x p ((row p x).mp inRow).2, current.depth p (List.mem_filter.mp inHit).1]
  · intro x depth passed
    cases edge : q.forest.parent.get x with
    | none =>
      have := L.root x edge
      omega
    | some p =>
      have earlier := L.child x p edge
      have passedParent := pass_parent valid down edge passed
      obtain ⟨k,key,_⟩ := (passes_iff q admit x).mp passed
      exact List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr
        ⟨current.covers p (by omega) passedParent,passedParent⟩,
          (row p x).mpr ⟨(valid.keyLive x).mpr ⟨k,key⟩,edge⟩⟩

private theorem scan_exact {q : Queue n W} (valid : Invariant q) (r : Rows q.forest) {admit : W → Bool}
    (down : Downward admit) {L : Levels q.forest} (fuel d : Nat) (xs : List (Site n))
    (current : Layer q admit L d xs) :
    (∀ x, x ∈ (scan q admit fuel xs).handles ↔
      d ≤ L.depth x ∧ L.depth x < d+fuel ∧ passes q admit x = true) ∧
    (scan q admit fuel xs).handles.Nodup := by
  induction fuel generalizing d xs with
  | zero =>
    refine ⟨fun x => ?_, .nil⟩
    simp only [scan, List.not_mem_nil, Nat.add_zero, false_iff]
    omega
  | succ fuel ih =>
    let hit := xs.filter (passes q admit)
    let children := hit.flatMap (readChildren q.forest)
    obtain ⟨tail, unique⟩ := ih (d+1) children (next_layer valid r down current)
    have inHit (x : Site n) : x ∈ hit ↔ L.depth x = d ∧ passes q admit x = true := by
      rw [show hit=xs.filter (passes q admit) from rfl, List.mem_filter]
      exact ⟨fun h => ⟨current.depth x h.1,h.2⟩, fun h => ⟨current.covers x h.1 h.2,h.2⟩⟩
    rw [scan_step]
    change (∀ x, x ∈ hit ++ (scan q admit fuel children).handles ↔ _) ∧
      (hit ++ (scan q admit fuel children).handles).Nodup
    refine ⟨fun x => ?_, List.nodup_append.mpr ⟨current.unique.filter _, unique, ?_⟩⟩
    · rw [List.mem_append, inHit, tail]
      constructor
      · rintro (⟨eq, yes⟩ | ⟨lo, hi, yes⟩) <;> exact ⟨by omega, by omega, yes⟩
      · rintro ⟨lo, hi, yes⟩
        by_cases eq : L.depth x = d
        · exact .inl ⟨eq,yes⟩
        · exact .inr ⟨by omega,by omega,yes⟩
    · intro x first y rest equal
      subst y
      have := (inHit x).mp first
      have := (tail x).mp rest
      omega

omit [LinearOrder W] in
private theorem scan_work (q : Queue n W) (admit : W → Bool) (fuel : Nat) (xs : List (Site n)) :
    (scan q admit fuel xs).tests ≤ xs.length +
      ((scan q admit fuel xs).handles.map (fun x => (readChildren q.forest x).length)).sum := by
  induction fuel generalizing xs with
  | zero => simp [scan]
  | succ fuel ih =>
    let hit := xs.filter (passes q admit)
    let children := hit.flatMap (readChildren q.forest)
    have previous := ih children
    have length : children.length = (hit.map (fun x => (readChildren q.forest x).length)).sum := by
      exact List.length_flatMap
    rw [scan_step]
    change xs.length + (scan q admit fuel children).tests ≤ xs.length +
      ((hit ++ (scan q admit fuel children).handles).map (fun x => (readChildren q.forest x).length)).sum
    rw [List.map_append, List.sum_append, ←length]
    omega

theorem cached_iff {q : Queue n W} (valid : Invariant q) {admit : W → Bool} (down : Downward admit) :
    q.minimum.any (passes q admit) = true ↔ ∃ x, passes q admit x = true := by
  have least := valid.minimum
  cases ptr : q.minimum with
  | none =>
    rw [ptr] at least
    simp only [Option.any_none, Bool.false_eq_true, false_iff, not_exists]
    intro x yes
    obtain ⟨k,key,_⟩ := (passes_iff q admit x).mp yes
    rw [least x] at key
    contradiction
  | some best =>
    rw [ptr] at least
    obtain ⟨v, key, lower⟩ := least
    change passes q admit best = true ↔ _
    refine ⟨fun yes => ⟨best,yes⟩, ?_⟩
    rintro ⟨x, yes⟩
    obtain ⟨k,value,ok⟩ := (passes_iff q admit x).mp yes
    exact (passes_iff q admit best).mpr ⟨v,key,down v k (lower x k value) ok⟩

/-- Each qualifying physical handle is returned exactly once. No knowledge of the
result or of its cardinality is supplied to the heap traversal. -/
theorem exact_handles {q : Queue n W} (valid : Invariant q) {admit : W → Bool} (down : Downward admit) :
    (∀ x, x ∈ (report q admit).handles ↔ ∃ k, q.key.get x = some k ∧ admit k = true) ∧
      (report q admit).handles.Nodup := by
  obtain ⟨r⟩ := valid.rows
  obtain ⟨L⟩ := has_levels valid.parents
  unfold report
  split
  · obtain ⟨found, unique⟩ := scan_exact valid r down n 0 (roots q) (roots_layer valid r admit L)
    refine ⟨fun x => ?_, unique⟩
    simpa only [Nat.zero_le, Nat.zero_add, L.small, true_and] using
      (found x).trans (by simp [L.small, passes_iff])
  · rename_i miss
    have no := (cached_iff valid down).not.mp miss
    refine ⟨fun x => ?_, .nil⟩
    simp only [List.not_mem_nil, false_iff]
    exact fun key => no ⟨x,(passes_iff q admit x).mpr key⟩

/-- A failed open or closed threshold tests only the cached minimum. -/
theorem failed {q : Queue n W} (valid : Invariant q) {admit : W → Bool} (down : Downward admit)
    (empty : (report q admit).handles = []) : (report q admit).tests = 1 := by
  have no : ¬ ∃ x, passes q admit x = true := by
    rintro ⟨x,hit⟩
    have found := ((exact_handles valid down).1 x).mpr ((passes_iff q admit x).mp hit)
    simp [empty] at found
  simp [report, (cached_iff valid down).not.mpr no]

/-- On a nonempty report, every tested handle was a physical root or a child of
one of the returned handles. The latter cost obeys the batch degree bound. -/
theorem batch_work {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest)
    {admit : W → Bool} (down : Downward admit) (positive : 0 < (report q admit).handles.length) :
    let k := (report q admit).handles.length
    (report q admit).tests ≤ 1 + (roots q).length + (3*((liveSet q.forest).card/k).log2+9)*k := by
  let out := (report q admit).handles
  have unique : out.Nodup := (exact_handles valid down).2
  have card : out.toFinset.card = out.length := List.toFinset_card_of_nodup unique
  have live : out.toFinset ⊆ liveSet q.forest := by
    intro x inSet
    obtain ⟨k, key, _⟩ := ((exact_handles valid down).1 x).mp (List.mem_toFinset.mp inSet)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(valid.keyLive x).mpr ⟨k,key⟩⟩
  have bound := cert.batch_reads out.toFinset live (by rwa [card])
  rw [List.sum_toFinset _ unique,card] at bound
  have hit : q.minimum.any (passes q admit) = true := by
    by_contra absent
    simp [report,absent] at positive
  have work := scan_work q admit n (roots q)
  simp only [out, report, hit, ↓reduceIte] at bound ⊢
  omega

private theorem scan_all_rows {q : Queue n W} (valid : Invariant q) (rows : Rows q.forest)
    {admit : W → Bool} (down : Downward admit) {L : Levels q.forest} (fuel d : Nat) (xs : List (Site n))
    (current : Layer q admit L d xs) (enough : n ≤ d+fuel) :
    (scan q admit fuel xs).tests = xs.length +
      ((scan q admit fuel xs).handles.map (fun x => (readChildren q.forest x).length)).sum := by
  induction fuel generalizing d xs with
  | zero =>
    have empty : xs=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x present
      have atDepth := current.depth x present
      have small := L.small x
      omega
    simp [empty,scan]
  | succ fuel ih =>
    let hit := xs.filter (passes q admit)
    let children := hit.flatMap (readChildren q.forest)
    have paid := ih (d+1) children (next_layer valid rows down current) (by omega)
    have length : children.length = (hit.map (fun x => (readChildren q.forest x).length)).sum := List.length_flatMap
    rw [scan_step]
    change xs.length + (scan q admit fuel children).tests = xs.length +
      ((hit ++ (scan q admit fuel children).handles).map (fun x => (readChildren q.forest x).length)).sum
    rw [List.map_append,List.sum_append,←length,paid]

/-- On success the key-test meter counts the cached minimum plus exactly one test
per root/child successor visited by the physical linked-row reads. No final frontier
is silently truncated. Empty child rows require only their passing parent's lookup. -/
theorem physical_reads {q : Queue n W} (valid : Invariant q) {admit : W → Bool} (down : Downward admit)
    (positive : 0 < (report q admit).handles.length) :
    (report q admit).tests = 1 + (roots q).length +
      ((report q admit).handles.map (fun x => (readChildren q.forest x).length)).sum := by
  obtain ⟨rows⟩ := valid.rows
  obtain ⟨L⟩ := has_levels valid.parents
  have paid := scan_all_rows valid rows down n 0 (roots q) (roots_layer valid rows admit L) (by omega)
  have found : q.minimum.any (passes q admit) = true := by
    by_contra absent
    simp [report,absent] at positive
  simp only [report,found,↓reduceIte]
  omega

end UndirectedSSSP.HeapThresholdReport
