import AffordablePlacement

/-! Binary threshold queries on a cached path of affordable containers. -/

namespace UndirectedSSSP.IndexedAffordablePlacement

open MarkTree (Site)
open BarrierOrder (HeightOrdered unit)
open AffordablePlacement (Container highest pathLength)

/-- Find the first true index in `[start, start + length)`, returning the
exclusive end if none is present. The second result counts predicate calls. -/
def threshold (test : Nat → Bool) (start : Nat) : (length : Nat) → Nat × Nat
  | 0 => (start,0)
  | n + 1 =>
    let half := (n + 1) / 2
    let mid := start + half
    let next := if test mid then threshold test start half
      else threshold test (mid + 1) (n - half)
    (next.1,next.2 + 1)
termination_by length => length
decreasing_by all_goals omega

private structure FirstTrue (test : Nat → Bool) (start length index : Nat) : Prop where
  start_le : start ≤ index
  end_le : index ≤ start + length
  found : index < start + length → test index = true
  earlier : ∀ i, start ≤ i → i < index → test i = false

private theorem threshold_correct (test : Nat → Bool)
    (monotone : ∀ i j, i ≤ j → test i = true → test j = true) (start length : Nat) :
    FirstTrue test start length (threshold test start length).1 := by
  induction length using Nat.strong_induction_on generalizing start with
  | ind length ih =>
    cases length with
    | zero =>
      rw [threshold]
      exact ⟨le_rfl,by omega,fun h => (by omega : False).elim,fun _ _ _ => (by omega : False).elim⟩
    | succ n =>
      let half := (n + 1) / 2
      let mid := start + half
      have leftShort : half < n + 1 := by dsimp [half]; omega
      have rightShort : n - half < n + 1 := by omega
      have rightEnd : mid + 1 + (n - half) = start + (n + 1) := by dsimp [mid,half]; omega
      rw [threshold]
      by_cases yes : test mid = true
      · have step := ih half leftShort start
        change FirstTrue test start (n + 1) ((if test mid then threshold test start half
          else threshold test (mid + 1) (n - half)).1)
        rw [ite_eq_left yes]
        refine ⟨step.start_le,by have h := step.end_le; omega,?_,step.earlier⟩
        intro _
        rcases step.end_le.lt_or_eq with before | atMid
        · exact step.found before
        · rw [atMid]
          exact yes
      · have step := ih (n - half) rightShort (mid + 1)
        change FirstTrue test start (n + 1) ((if test mid then threshold test start half
          else threshold test (mid + 1) (n - half)).1)
        rw [ite_eq_right yes]
        refine ⟨by have h := step.start_le; omega,by simpa only [rightEnd] using step.end_le,
          fun h => step.found (rightEnd ▸ h),?_⟩
        intro i lower earlier
        by_cases hi : i ≤ mid
        · cases hit : test i
          · rfl
          · exact (yes (monotone i mid hi hit)).elim
        · exact step.earlier i (by omega) earlier

/-- Each call discards the examined midpoint and at least half of the
remaining candidates. -/
theorem threshold_comparisons (test : Nat → Bool) (start length limit : Nat)
    (size : length < 2 ^ limit) : (threshold test start length).2 ≤ limit := by
  induction limit generalizing start length with
  | zero =>
    have empty : length = 0 := by simpa using size
    simp [empty,threshold]
  | succ limit ih =>
    cases length with
    | zero => simp [threshold]
    | succ n =>
      have left : (n + 1) / 2 < 2 ^ limit := by rw [Nat.pow_succ] at size; omega
      have right : n - (n + 1) / 2 < 2 ^ limit := by rw [Nat.pow_succ] at size; omega
      rw [threshold]
      split
      · exact Nat.succ_le_succ (ih start _ left)
      · exact Nat.succ_le_succ (ih _ _ right)

private def indexedTest (rows : Array α) (test : α → Bool) (i : Nat) : Bool :=
  (rows[i]?).elim true test

private theorem indexedTest_at {rows : Array α} {test : α → Bool} {i : Nat} (hi : i < rows.size) :
    indexedTest rows test i = test rows[i] := by
  simp [indexedTest, Array.getElem?_eq_getElem hi]

private theorem indexedTest_monotone (rows : Array α) (test : α → Bool)
    (ordered : rows.toList.Pairwise (fun a b => test a = true → test b = true)) :
    ∀ i j, i ≤ j → indexedTest rows test i = true → indexedTest rows test j = true := by
  intro i j indices hit
  by_cases hj : j < rows.size
  · have hi := lt_of_le_of_lt indices hj
    rw [indexedTest_at hi] at hit
    rw [indexedTest_at hj]
    rcases indices.lt_or_eq with before | rfl
    · have order := (List.pairwise_iff_getElem.mp ordered) i j
        (by simpa only [Array.length_toList] using hi) (by simpa only [Array.length_toList] using hj) before
      exact order hit
    · exact hit
  · simp [indexedTest, Array.getElem?_eq_none (Nat.le_of_not_lt hj)]

private theorem array_find (rows : Array α) (test : α → Bool)
    (ordered : rows.toList.Pairwise (fun a b => test a = true → test b = true)) :
    rows[(threshold (indexedTest rows test) 0 rows.size).1]? = rows.toList.find? test := by
  let i := (threshold (indexedTest rows test) 0 rows.size).1
  have result := threshold_correct (indexedTest rows test)
    (indexedTest_monotone rows test ordered) 0 rows.size
  change rows[i]? = _
  by_cases inside : i < rows.size
  · rw [Array.getElem?_eq_getElem inside]
    symm
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨?_, i, (by simpa only [Array.length_toList] using inside), Array.getElem_toList _, ?_⟩
    · have hit := result.found (by simpa only [Nat.zero_add] using inside)
      change indexedTest rows test i = true at hit
      simpa only [indexedTest_at inside] using hit
    · intro j hj
      have previous := result.earlier j (Nat.zero_le j) hj
      rw [indexedTest_at (hj.trans inside)] at previous
      simp [Array.getElem_toList, previous]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
    symm
    apply List.find?_eq_none.mpr
    intro x mem
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
    have hj' : j < rows.size := by simpa only [Array.length_toList] using hj
    have before := result.earlier j (Nat.zero_le j) (hj'.trans_le (Nat.le_of_not_lt inside))
    rw [indexedTest_at hj'] at before
    simp only [← eq, Array.getElem_toList, before, Bool.false_eq_true, not_false_eq_true]

/-- Binary search on an already cached array. The array is retained by the
caller; each query reads only the tested midpoint and the final result. -/
def searchArray (rows : Array α) (test : α → Bool) : Option α × Nat :=
  let found := threshold (indexedTest rows test) 0 rows.size
  (rows[found.1]?,found.2)

theorem searchArray_exact (rows : Array α) (test : α → Bool)
    (ordered : rows.toList.Pairwise (fun a b => test a = true → test b = true)) :
    (searchArray rows test).1=rows.toList.find? test :=
  array_find rows test ordered

theorem searchArray_comparisons (rows : Array α) (test : α → Bool) :
    (searchArray rows test).2≤rows.size.log2+1 :=
  threshold_comparisons _ _ _ _ Nat.lt_log2_self

variable {tree : MarkTree.Tree ℝ}

private def path : {tree : MarkTree.Tree ℝ} → Site tree → List (Container tree × ℝ)
  | _, .vertex _ => [(.here,0)]
  | .join _ w _, .left x => (.here,w) :: (path x).map (fun (c,v) => (.left c,v))
  | .join _ w _, .right x => (.here,w) :: (path x).map (fun (c,v) => (.right c,v))

private theorem path_size (x : Site tree) : (path x).length = pathLength x := by
  induction x <;> simp_all [path,pathLength]

private theorem path_units (x : Site tree) (row : Container tree × ℝ) (h : row ∈ path x) :
    row.2 = row.1.height := by
  induction x with
  | vertex =>
    obtain rfl : row = (.here,0) := by simpa only [path,List.mem_singleton] using h
    rfl
  | left x ih =>
    rcases List.mem_cons.mp h with rfl | below
    · rfl
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp below
      exact ih a ha
  | right x ih =>
    rcases List.mem_cons.mp h with rfl | below
    · rfl
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp below
      exact ih a ha

private theorem path_ordered (ordered : HeightOrdered tree) (x : Site tree) :
    (path x).Pairwise (fun a b => b.2 ≤ a.2) := by
  induction x with
  | vertex => simp [path]
  | left x ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_map.mpr (ih ordered.2.2.1)⟩
    intro row mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact (path_units x a ha).le.trans ((a.1.height_le ordered.2.2.1).trans ordered.1)
  | right x ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_map.mpr (ih ordered.2.2.2)⟩
    intro row mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact (path_units x a ha).le.trans ((a.1.height_le ordered.2.2.2).trans ordered.2.1)

section Algorithm

variable [DecidableLE ℝ]

private theorem path_highest (budget : ℝ) (x : Site tree) :
    (((path x).find? (fun e => decide (e.2 ≤ budget))).getD (Container.leaf x,0)).1 =
      highest budget x := by
  induction x with
  | vertex =>
    by_cases pay : 0 ≤ budget <;> simp [path, Container.leaf, highest, AffordablePlacement.locate, pay]
  | left x ih =>
    rw [AffordablePlacement.highest_left]
    simp only [path, Container.leaf, List.find?_cons, List.find?_map, Function.comp_def]
    rename_i l r w
    by_cases yes : w ≤ budget
    · simp [yes]
    · simp only [yes, decide_false, ite_false]
      cases h : (path x).find? (fun e => decide (e.2 ≤ budget)) <;> rw [h] at ih <;> simp_all
  | right x ih =>
    rw [AffordablePlacement.highest_right]
    simp only [path, Container.leaf, List.find?_cons, List.find?_map, Function.comp_def]
    rename_i l r w
    by_cases yes : w ≤ budget
    · simp [yes]
    · simp only [yes, decide_false, ite_false]
      cases h : (path x).find? (fun e => decide (e.2 ≤ budget)) <;> rw [h] at ih <;> simp_all

end Algorithm

open AffordablePlacement (Address Role)

structure Row (tree : MarkTree.Tree ℝ) where
  container : Container tree
  price : ℝ
  front : Address tree
  rear : Address tree

private def Row.mkCached (entry : Container tree × ℝ) : Row tree :=
  ⟨entry.1,entry.2,Address.first entry.1 0,Address.last entry.1 0⟩

/-- This array belongs to one actual old-site address. Each entry contains
its ancestor and cached price and group coordinates. The provenance fields
are proof-only. -/
structure Cache (anchor : Site tree) where
  rows : Array (Row tree)
  fallback : Row tree
  path_of : rows.toList = (path anchor).map Row.mkCached
  leaf_of : fallback = Row.mkCached (Container.leaf anchor,0)

/-- Build a cache for one anchor. Repeated role queries reuse the same array. -/
def prepare (anchor : Site tree) : Cache anchor :=
  ⟨((path anchor).map Row.mkCached).toArray, Row.mkCached (Container.leaf anchor,0),
    by simp, rfl⟩

theorem rows_size {anchor : Site tree} (cache : Cache anchor) :
    cache.rows.size = pathLength anchor := by
  rw [← Array.length_toList, cache.path_of, List.length_map, path_size]

section Queries

variable [DecidableLE ℝ]

private def accepts (budget : ℝ) (r : Row tree) : Bool :=
  decide (r.price ≤ budget)

/-- Return the selected row and actual number of midpoint comparisons. No
height or group-coordinate computation is needed during a query. -/
def read {anchor : Site tree} (cache : Cache anchor) (budget : ℝ) : Row tree × Nat :=
  let result := threshold (indexedTest cache.rows (accepts budget)) 0 cache.rows.size
  (cache.rows[result.1]?.getD cache.fallback, result.2)

private theorem read_row {anchor : Site tree} (cache : Cache anchor)
    (ordered : HeightOrdered tree) (budget : ℝ) :
    (read cache budget).1 = Row.mkCached
      (((path anchor).find? (fun e => decide (e.2 ≤ budget))).getD (Container.leaf anchor,0)) := by
  have sorted : cache.rows.toList.Pairwise
      (fun a b => accepts budget a = true → accepts budget b = true) := by
    rw [cache.path_of]
    apply List.pairwise_map.mpr
    apply (path_ordered ordered anchor).imp
    intro a b h ha
    exact decide_eq_true ((show b.2 ≤ a.2 from h).trans (of_decide_eq_true ha))
  unfold read
  dsimp only
  rw [array_find cache.rows (accepts budget) sorted, cache.path_of, cache.leaf_of, List.find?_map]
  change (((path anchor).find? (fun e => decide (e.2 ≤ budget))).map Row.mkCached).getD _ = _
  cases (path anchor).find? (fun e => decide (e.2 ≤ budget)) <;> rfl

/-- The indexed query chooses the same highest affordable ancestor as the
old-tree structural search. -/
theorem read_highest {anchor : Site tree} (cache : Cache anchor)
    (ordered : HeightOrdered tree) (budget : ℝ) :
    (read cache budget).1.container = highest budget anchor := by
  rw [read_row cache ordered budget]
  exact path_highest budget anchor

theorem read_comparisons {anchor : Site tree} (cache : Cache anchor) (budget : ℝ) :
    (read cache budget).2 ≤ (pathLength anchor).log2 + 1 := by
  unfold read
  have count := threshold_comparisons (indexedTest cache.rows (accepts budget)) 0 cache.rows.size
    (cache.rows.size.log2 + 1) Nat.lt_log2_self
  simpa only [rows_size cache] using count

/-- Keep the selected cached front or rear coordinate and install the role's
rank within that group. -/
def place (role : Role tree) (cache : Cache role.anchor) : Address tree × Nat :=
  let chosen := read cache role.budget
  let group := if role.atFront then chosen.1.front else chosen.1.rear
  ({group with rank := role.rank},chosen.2)

theorem place_correct (role : Role tree) (cache : Cache role.anchor) (ordered : HeightOrdered tree) :
    (place role cache).1 = AffordablePlacement.place role := by
  have identity := path_highest role.budget role.anchor
  unfold place AffordablePlacement.place
  dsimp only
  rw [read_row cache ordered role.budget]
  unfold Row.mkCached
  rw [identity]
  split <;> rfl

theorem place_comparisons (role : Role tree) (cache : Cache role.anchor) :
    (place role cache).2 ≤ (pathLength role.anchor).log2 + 1 :=
  read_comparisons cache role.budget

end Queries

/-- One table entry per supplied old anchor. Multiple directional or memory
roles at that anchor can reference one immutable cached path. -/
structure Index {n : Nat} (anchors : Fin n → Site tree) where
  paths : Vector (Σ a : Site tree, Cache a) n
  source : ∀ i, (paths.get i).1 = anchors i

def prepareIndex {n : Nat} (anchors : Fin n → Site tree) : Index anchors where
  paths := Vector.ofFn fun i => ⟨anchors i,prepare (anchors i)⟩
  source := by
    intro i
    rw [show (Vector.ofFn (fun j => (⟨anchors j, prepare (anchors j)⟩ :
      Σ a : Site tree, Cache a))).get i = ⟨anchors i,prepare (anchors i)⟩ from Vector.getElem_ofFn i.isLt]

def Index.get {n : Nat} {anchors : Fin n → Site tree} (index : Index anchors) (i : Fin n) :
    Cache (anchors i) :=
  index.source i ▸ (index.paths.get i).2

/-- Use an existing anchor entry for each role budget and group. -/
def Index.place [DecidableLE ℝ] {n : Nat} {anchors : Fin n → Site tree}
    (index : Index anchors) (i : Fin n) (budget : ℝ) (front : Bool) (rank : Nat) :
    Address tree × Nat :=
  IndexedAffordablePlacement.place ⟨anchors i,budget,front,rank⟩ (index.get i)

theorem Index.place_spec [DecidableLE ℝ] {n : Nat} {anchors : Fin n → Site tree}
    (index : Index anchors) (ordered : HeightOrdered tree) (i : Fin n)
    (budget : ℝ) (front : Bool) (rank : Nat) :
    ((index.place i budget front rank).1 =
      AffordablePlacement.place ⟨anchors i,budget,front,rank⟩) ∧
    (index.place i budget front rank).2 ≤ (pathLength (anchors i)).log2 + 1 :=
  ⟨place_correct _ _ ordered,place_comparisons _ _⟩

end UndirectedSSSP.IndexedAffordablePlacement
