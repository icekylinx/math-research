import NativeBucketHierarchy
import NativeCheapSiblingOrder

/-! Dense native-leaf indices for one actual hierarchy cut. The cut subtrees
are enumerated once and each leaf installs its own compact class ID. -/
namespace UndirectedSSSP.NativeMergeIndex

open NativeMergeHierarchy (Tree Class State Link)
open Bottleneck (Path)
open scoped NNReal

variable {n k : Nat} {I W : Type*}

private def leavesAt (s : State n I W) (i : Fin n) : List (Fin n) :=
  ((s.trees.get i).toList).flatMap Tree.leaves

private theorem forest_leaves (s : State n I W) :
    (NativeMergeHierarchy.forest s).flatMap Tree.leaves = (List.finRange n).flatMap (leavesAt s) := by
  rw [NativeMergeHierarchy.forest,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  rfl

private theorem leavesAt_iff (s : State n I W) (i x : Fin n) :
    x ∈ leavesAt s i ↔ NativeMergeHierarchy.owns s i x := by
  simp [leavesAt,NativeMergeHierarchy.owns,Option.mem_toList,eq_comm]

theorem forest_unique (s : State n I W) (valid : NativeMergeHierarchy.Valid s) :
    ((NativeMergeHierarchy.forest s).flatMap Tree.leaves).Nodup := by
  rw [forest_leaves,List.nodup_flatMap]
  constructor
  · intro i _
    cases rs : s.trees.get i with
    | none => simp [leavesAt,rs]
    | some t => simpa [leavesAt,rs] using valid.unique i t rs
  · apply (List.nodup_finRange n).imp
    intro a b different
    apply List.disjoint_left.2
    intro x atA atB
    have inA := (valid.cells a x).1 ((leavesAt_iff _ _ _).1 atA)
    have inB := (valid.cells b x).1 ((leavesAt_iff _ _ _).1 atB)
    exact different (inA.symm.trans inB)

theorem forest_covers (s : State n I W) (valid : NativeMergeHierarchy.Valid s) (x : Fin n) :
    x ∈ (NativeMergeHierarchy.forest s).flatMap Tree.leaves := by
  have owns := (valid.cells _ x).2 rfl
  obtain ⟨t,read,inside⟩ := owns
  exact List.mem_flatMap.2 ⟨t,(NativeMergeHierarchy.mem_forest _ _).2 ⟨_,read⟩,inside⟩

private theorem cut_leaves (accept : W → Bool) (t : Tree n I W) :
    (t.cutSubtrees accept).flatMap Tree.leaves = t.leaves := by
  induction t with
  | leaf x => simp [Tree.cutSubtrees]
  | join l e r il ir =>
    unfold Tree.cutSubtrees
    split
    · simp
    · rw [List.flatMap_append,il,ir]
      rfl

theorem cutForest_leaves (s : State n I W) (accept : W → Bool) :
    (NativeMergeHierarchy.cutForest s accept).flatMap Tree.leaves =
      (NativeMergeHierarchy.forest s).flatMap Tree.leaves := by
  simp only [NativeMergeHierarchy.cutForest,List.flatMap_assoc,cut_leaves]

private def write (table : Vector (Option (Fin k)) n) (x : Fin n × Fin k) :
    Vector (Option (Fin k)) n := table.set x.1.val (some x.2) x.1.isLt

private theorem write_read (table : Vector (Option (Fin k)) n) (x : Fin n) (row : Fin n × Fin k) :
    (write table row).get x = if row.1 = x then some row.2 else table.get x := by
  change (table.set row.1.val (some row.2) row.1.isLt)[x.val] = _
  simp only [Vector.getElem_set,Fin.val_inj]
  rfl

private def recordTree (i : Fin k) : Tree n I W → List (Fin n × Fin k) → List (Fin n × Fin k)
  | .leaf x, tail => (x,i) :: tail
  | .join l _ r, tail => recordTree i l (recordTree i r tail)

private theorem recordTree_exact (i : Fin k) (t : Tree n I W) (tail : List (Fin n × Fin k)) :
    recordTree i t tail = (t.leaves.map (fun x => (x,i))) ++ tail := by
  induction t generalizing tail with
  | leaf x => rfl
  | join l e r il ir => simp [recordTree,il,ir,Tree.leaves,List.append_assoc]

private def entries (cs : Vector (Tree n I W) k) : List (Fin n × Fin k) :=
  (List.finRange k).foldr (fun i tail => recordTree i (cs.get i) tail) []

private theorem entries_layout (cs : Vector (Tree n I W) k) :
    entries cs = (List.finRange k).flatMap (fun i => (cs.get i).leaves.map fun x => (x,i)) := by
  have each (ids : List (Fin k)) :
      ids.foldr (fun i tail => recordTree i (cs.get i) tail) [] =
        ids.flatMap (fun i => (cs.get i).leaves.map fun x => (x,i)) := by
    induction ids with
    | nil => rfl
    | cons i ids ih => rw [List.foldr_cons,recordTree_exact,ih,List.flatMap_cons]
  exact each _

private theorem entries_iff (cs : Vector (Tree n I W) k) (x : Fin n) (i : Fin k) :
    (x,i) ∈ entries cs ↔ x ∈ (cs.get i).leaves := by
  simp [entries_layout]

private def fill (cs : Vector (Tree n I W) k) : Vector (Option (Fin k)) n :=
  (entries cs).foldl write (Vector.replicate n none)

private theorem writes_once (xs : List (Fin n × Fin k)) (table : Vector (Option (Fin k)) n)
    (x : Fin n) (i : Fin k) (found : (x,i) ∈ xs ∨ table.get x = some i)
    (unique : ∀ j, (x,j) ∈ xs → j = i) :
    (xs.foldl write table).get x = some i := by
  induction xs generalizing table with
  | nil => simpa using found
  | cons row rest ih =>
    obtain ⟨y,j⟩ := row
    apply ih _ _ (fun j mem => unique j (List.mem_cons_of_mem _ mem))
    by_cases h : y = x
    · subst y
      exact .inr (by simp [write_read,unique j List.mem_cons_self])
    · have read : (write table (y,j)).get x = table.get x := by simp [write_read,h]
      rcases found with mem | last
      · rcases List.mem_cons.1 mem with eq | tail
        · exact (h (congrArg Prod.fst eq).symm).elim
        · exact .inl tail
      · exact .inr (read.trans last)

private def vectorize (ts : List (Tree n I W)) : Vector (Tree n I W) ts.length :=
  ⟨ts.toArray,List.size_toArray⟩

private theorem read_vectorize (ts : List (Tree n I W)) (i : Fin ts.length) :
    (vectorize ts).get i = ts.get i := by
  exact List.getElem_toArray _

private theorem leaves_cover (ts : List (Tree n I W))
    (cover : ∀ x : Fin n, x ∈ ts.flatMap Tree.leaves) (x : Fin n) :
    ∃ i, x ∈ ((vectorize ts).get i).leaves := by
  obtain ⟨t,seen,inside⟩ := List.mem_flatMap.1 (cover x)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.1 seen
  refine ⟨⟨i,hi⟩,?_⟩
  rw [read_vectorize]
  rw [show ts.get ⟨i,hi⟩ = t from eq]
  exact inside

private theorem leaves_unique (ts : List (Tree n I W)) (unique : (ts.flatMap Tree.leaves).Nodup)
    {x : Fin n} {i j : Fin ts.length} (first : x ∈ ((vectorize ts).get i).leaves)
    (second : x ∈ ((vectorize ts).get j).leaves) : i = j := by
  rw [read_vectorize] at first second
  have disjoint := (List.nodup_flatMap.1 unique).2
  rcases lt_trichotomy i j with less | equal | more
  · exact (List.disjoint_left.1 (disjoint.rel_get_of_lt less) first second).elim
  · exact equal
  · exact (List.disjoint_left.1 (disjoint.rel_get_of_lt more) second first).elim

private theorem filled (ts : List (Tree n I W)) (unique : (ts.flatMap Tree.leaves).Nodup)
    (x : Fin n) (i : Fin ts.length) (inside : x ∈ ((vectorize ts).get i).leaves) :
    (fill (vectorize ts)).get x = some i :=
  writes_once _ _ x i (.inl ((entries_iff _ _ _).2 inside))
    (fun _ mem => leaves_unique ts unique ((entries_iff _ _ _).1 mem) inside)

private theorem some_owner (ts : List (Tree n I W)) (unique : (ts.flatMap Tree.leaves).Nodup)
    (cover : ∀ x : Fin n, x ∈ ts.flatMap Tree.leaves) (x : Fin n) :
    (fill (vectorize ts)).get x ≠ none := by
  obtain ⟨i,inside⟩ := leaves_cover ts cover x
  rw [filled ts unique x i inside]
  exact Option.some_ne_none _

private def unwrap : (o : Option α) → o ≠ none → α
  | some a, _ => a
  | none, absent => (absent rfl).elim

private theorem some_unwrap (o : Option α) (present : o ≠ none) :
    some (unwrap o present) = o := by
  cases o with
  | some => rfl
  | none => exact (present rfl).elim

structure Indexed (n : Nat) (I W : Type*) where
  count : Nat
  trees : Vector (Tree n I W) count
  owner : Vector (Fin count) n

/-- The output vector reads the original leaf's compact cut class in one
indexed access. All writes in the constructor are uniquely addressed. -/
def pack (ts : List (Tree n I W)) (unique : (ts.flatMap Tree.leaves).Nodup)
    (cover : ∀ x : Fin n, x ∈ ts.flatMap Tree.leaves) : Indexed n I W :=
  let cells := fill (vectorize ts)
  ⟨ts.length,vectorize ts,Vector.ofFn (fun x => unwrap (cells.get x) (some_owner ts unique cover x))⟩

theorem pack_exact (ts : List (Tree n I W)) (unique : (ts.flatMap Tree.leaves).Nodup)
    (cover : ∀ x : Fin n, x ∈ ts.flatMap Tree.leaves)
    (x : Fin n) (i : Fin ts.length) :
    (pack ts unique cover).owner.get x = i ↔ x ∈ ((pack ts unique cover).trees.get i).leaves := by
  let index := pack ts unique cover
  have read : some (index.owner.get x) = (fill (vectorize ts)).get x := by
    change some ((Vector.ofFn (fun y =>
      unwrap ((fill (vectorize ts)).get y) (some_owner ts unique cover y))).get x) = _
    have get : (Vector.ofFn (fun y =>
      unwrap ((fill (vectorize ts)).get y) (some_owner ts unique cover y))).get x =
      unwrap ((fill (vectorize ts)).get x) (some_owner ts unique cover x) :=
      Vector.getElem_ofFn x.isLt
    rw [get,some_unwrap]
  change index.owner.get x = i ↔ x ∈ ((vectorize ts).get i).leaves
  constructor
  · intro same
    obtain ⟨j,inside⟩ := leaves_cover ts cover x
    have eq := Option.some.inj ((filled ts unique x j inside).symm.trans read.symm)
    rw [same] at eq
    exact eq ▸ inside
  · intro inside
    exact Option.some.inj (read.trans (filled ts unique x i inside))

private def cutOnto (accept : W → Bool) : Tree n I W → List (Tree n I W) → List (Tree n I W)
  | .leaf x, tail => .leaf x :: tail
  | .join l e r, tail =>
      if accept e.height then .join l e r :: tail else cutOnto accept l (cutOnto accept r tail)

private theorem cutOnto_exact (accept : W → Bool) (t : Tree n I W) (tail : List (Tree n I W)) :
    cutOnto accept t tail = t.cutSubtrees accept ++ tail := by
  induction t generalizing tail with
  | leaf => rfl
  | join l e r il ir =>
    cases h : accept e.height <;> simp [cutOnto,Tree.cutSubtrees,h,il,ir,List.append_assoc]

private def linearCut (s : State n I W) (accept : W → Bool) : List (Tree n I W) :=
  (NativeMergeHierarchy.forest s).foldr (cutOnto accept) []

private theorem linearCut_exact (s : State n I W) (accept : W → Bool) :
    linearCut s accept = NativeMergeHierarchy.cutForest s accept := by
  have listCut (xs : List (Tree n I W)) :
      xs.foldr (cutOnto accept) [] = xs.flatMap (Tree.cutSubtrees accept) := by
    induction xs with
    | nil => rfl
    | cons t ts ih => simp [cutOnto_exact,ih]
  exact listCut _

/-- Compile the partition from the actual UF hierarchy, preserving every
native address even for an empty stream or a root with no planning row.
Both depth-first passes prepend into shared accumulators. -/
def cutIndex (s : State n I W) (valid : NativeMergeHierarchy.Valid s) (accept : W → Bool) :
    Indexed n I W :=
  let roots := linearCut s accept
  have leaves : roots.flatMap Tree.leaves = (NativeMergeHierarchy.forest s).flatMap Tree.leaves :=
    (congrArg (List.flatMap Tree.leaves) (linearCut_exact s accept)).trans (cutForest_leaves s accept)
  pack roots (leaves.symm ▸ forest_unique s valid) (fun x => leaves.symm ▸ forest_covers s valid x)

theorem cutIndex_roster (s : State n I W) (valid : NativeMergeHierarchy.Valid s) (accept : W → Bool) :
    (cutIndex s valid accept).count = (NativeMergeHierarchy.cutForest s accept).length :=
  congrArg List.length (linearCut_exact s accept)

theorem cutIndex_exact (s : State n I W) (valid : NativeMergeHierarchy.Valid s) (accept : W → Bool)
    (x : Fin n) (i : Fin (cutIndex s valid accept).count) :
    (cutIndex s valid accept).owner.get x = i ↔
      x ∈ ((cutIndex s valid accept).trees.get i).leaves := by
  unfold cutIndex
  apply pack_exact

theorem cutIndex_same (s : State n I W) (valid : NativeMergeHierarchy.Valid s)
    (accept : W → Bool) (x y : Fin n) :
    (cutIndex s valid accept).owner.get x = (cutIndex s valid accept).owner.get y ↔
      Class s (fun w => accept w = true) x y := by
  let result := cutIndex s valid accept
  have classes : (∃ t ∈ NativeMergeHierarchy.cutForest s accept, x ∈ t.leaves ∧ y ∈ t.leaves)
      ↔ Class s (fun w => accept w = true) x y := by
    rw [NativeMergeHierarchy.class_in_forest]
    constructor
    · rintro ⟨t,listed,src,dst⟩
      obtain ⟨node,root,mem⟩ := List.mem_flatMap.1 listed
      exact ⟨node,root,(node.cutSubtrees_exact accept x y).1 ⟨t,mem,src,dst⟩⟩
    · rintro ⟨node,root,inside⟩
      obtain ⟨t,listed,src,dst⟩ := (node.cutSubtrees_exact accept x y).2 inside
      exact ⟨t,List.mem_flatMap.2 ⟨node,root,listed⟩,src,dst⟩
  rw [← classes]
  constructor
  · intro same
    let i := result.owner.get x
    refine ⟨result.trees.get i,?_,(cutIndex_exact s valid accept x i).1 rfl,
      (cutIndex_exact s valid accept y i).1 same.symm⟩
    have mem : result.trees.get i ∈ linearCut s accept :=
      (read_vectorize _ i).symm ▸ List.getElem_mem (show i.val < (linearCut s accept).length from i.isLt)
    exact linearCut_exact s accept ▸ mem
  · rintro ⟨t,found,src,dst⟩
    have present : t ∈ linearCut s accept := (linearCut_exact s accept).symm ▸ found
    obtain ⟨slot,hs,read⟩ := List.mem_iff_getElem.1 present
    let i : Fin result.count := ⟨slot,hs⟩
    have node : result.trees.get i = t := (read_vectorize _ i).trans read
    exact ((cutIndex_exact s valid accept x i).2 (node.symm ▸ src)).trans
      ((cutIndex_exact s valid accept y i).2 (node.symm ▸ dst)).symm

section Buckets

variable {m q b : Nat}

noncomputable def bucketIndex (heights : Vector ℝ≥0 b) (events : List (NativeBucketHierarchy.Registered n q m b))
    (threshold : ℝ≥0) : Indexed (n + q) (NativeBucketHierarchy.Source n q m) ℝ≥0 :=
  cutIndex (NativeBucketHierarchy.build heights events) (NativeMergeHierarchy.build_valid _)
    (fun w => decide (w < threshold))

theorem bucketIndex_exact (heights : Vector ℝ≥0 b)
    (events : List (NativeBucketHierarchy.Registered n q m b))
    (ascending : ∀ x y, x ≤ y → heights.get x ≤ heights.get y) (threshold : ℝ≥0) (x y : Fin (n + q)) :
    (bucketIndex heights events threshold).owner.get x = (bucketIndex heights events threshold).owner.get y ↔
      Path (NativeBucketHierarchy.atHeight heights events (· < threshold)) x y := by
  have exact :=
    cutIndex_same (NativeBucketHierarchy.build heights events) (NativeMergeHierarchy.build_valid _)
      (fun w => decide (w < threshold)) x y
  change (bucketIndex heights events threshold).owner.get x =
    (bucketIndex heights events threshold).owner.get y ↔ _
  unfold bucketIndex
  rw [exact]
  have same : (fun w : ℝ≥0 => decide (w < threshold) = true) = (· < threshold) :=
    funext (fun _ => decide_eq_true_eq)
  rw [same]
  exact NativeBucketHierarchy.build_exact heights events ascending _ (fun h t => h.trans_lt t) x y

end Buckets

section Shadows

open ShadowCompiler (Input Geometry identify quotientArc)
open NativeCheapSiblingOrder (CheapRow selected indexed transpose)
open NativeSCCDFS (Edge)

variable {q b : Nat} {C D : Type*} [DecidableEq C] [LinearOrder D]

def roleClass (roster : Indexed (n + q) I W) (x : Fin q) : Fin roster.count :=
  roster.owner.get (x.natAdd n)

/-- Shadow-only classes do not need an artificial atom name. Only actual
planning endpoints appear in these row arrays. -/
def shadowRows (roster : Indexed (n + q) I W) (p : Input q b C D) (cut : D) :
    List (CheapRow q roster.count D) :=
  selected p cut (fun x => some (roleClass roster x))

/-- The rotation-free shadow-cycle theorem applies directly when the cut
classes agree on original planning roles with the atom/core quotient. -/
theorem shadowRows_acyclic (roster : Indexed (n + q) I W) (p : Input q b C D)
    (geo : Geometry p) (cut : D)
    (classes : ∀ x y, roleClass roster x = roleClass roster y ↔ identify p cut x = identify p cut y) :
    NativeMergeHierarchy.Acyclic (indexed (shadowRows roster p cut) false) := by
  let rows := indexed (shadowRows roster p cut) false
  have actual {i j : Fin roster.count} (step : Edge rows i j) :
      ∃ e ∈ p.rows, e.cost < cut ∧ roleClass roster e.tail = i ∧
        roleClass roster e.head = j ∧ i ≠ j := by
    obtain ⟨row,mem,a,z⟩ := (NativeCheapSiblingOrder.indexed_exact _ _ _ _).1 step
    change row.tail = i at a
    change row.head = j at z
    subst i
    subst j
    have found := (NativeCheapSiblingOrder.selected_exact p cut _ row).1 mem
    simp only [Option.some.injEq] at found
    exact ⟨row.old,found⟩
  have walk {i j : Fin roster.count} (steps : Path (Edge rows) i j) :
      ∀ x y, roleClass roster x = i → roleClass roster y = j →
        Path (quotientArc p cut) (identify p cut x) (identify p cut y) := by
    induction steps with
    | nil =>
      intro x y a z
      have same := (classes x y).1 (a.trans z.symm)
      rw [same]
      exact .nil _
    | cons edge _ ih =>
      intro x y a z
      obtain ⟨row,mem,light,source,dest,_⟩ := actual edge
      have same := (classes row.tail x).1 (source.trans a.symm)
      exact .cons ⟨row,mem,light,same,rfl⟩ (ih row.head y dest z)
  intro i j edge back
  obtain ⟨row,mem,light,tailAt,headAt,different⟩ := actual edge
  have there : quotientArc p cut (identify p cut row.tail) (identify p cut row.head) :=
    ⟨row,mem,light,rfl,rfl⟩
  have same := ShadowCompiler.acyclic p geo cut there (walk back row.head row.tail headAt tailAt)
  exact different (tailAt.symm.trans (((classes row.tail row.head).2 same).trans headAt))

def shadowOrder (roster : Indexed (n + q) I W) (p : Input q b C D)
    (geo : Geometry p) (cut : D)
    (classes : ∀ x y, roleClass roster x = roleClass roster y ↔ identify p cut x = identify p cut y) :
    Vector (Fin roster.count) roster.count :=
  let rs := shadowRows roster p cut
  NativeMergeHierarchy.siblingSites (indexed rs false) (indexed rs true) (transpose rs)
    (shadowRows_acyclic roster p geo cut classes)

theorem shadowOrder_forward (roster : Indexed (n + q) I W) (p : Input q b C D)
    (geo : Geometry p) (cut : D)
    (classes : ∀ x y, roleClass roster x = roleClass roster y ↔ identify p cut x = identify p cut y)
    {i j : Fin roster.count} (row : CheapRow q roster.count D)
    (mem : row ∈ shadowRows roster p cut)
    (source : row.tail = (shadowOrder roster p geo cut classes).get i)
    (target : row.head = (shadowOrder roster p geo cut classes).get j) : i < j := by
  apply NativeMergeHierarchy.siblingSites_forward (transpose (shadowRows roster p cut))
    (shadowRows_acyclic roster p geo cut classes)
  exact (NativeCheapSiblingOrder.indexed_exact _ false _ _).2 ⟨row,mem,source,target⟩

variable {m buckets : Nat}

/-- Apply the role-order compiler to the actual bucket hierarchy. The
correspondence premise refers only to retained physical shadow paths
between two planning roles, leaving pure shadow classes unnamed. -/
noncomputable def bucketShadowOrder (heights : Vector ℝ≥0 buckets)
    (events : List (NativeBucketHierarchy.Registered n q m buckets))
    (ascending : ∀ x y, x ≤ y → heights.get x ≤ heights.get y) (threshold : ℝ≥0)
    (p : Input q b C D) (geo : Geometry p) (cut : D)
    (physical : ∀ x y : Fin q,
      Path (NativeBucketHierarchy.atHeight heights events (· < threshold)) (x.natAdd n) (y.natAdd n)
        ↔ identify p cut x = identify p cut y) :
    Vector (Fin (bucketIndex heights events threshold).count) (bucketIndex heights events threshold).count :=
  shadowOrder (bucketIndex heights events threshold) p geo cut (fun x y =>
    (bucketIndex_exact heights events ascending threshold _ _).trans (physical x y))

end Shadows

end UndirectedSSSP.NativeMergeIndex
