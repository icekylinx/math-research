import NativeSCCDFS

/-! Kosaraju's two dense DFS passes with sink-first component numbering. -/
namespace UndirectedSSSP.NativeSCC

open Bottleneck (Path)
open NativeSCCDFS
open scoped BigOperators

variable {n : Nat}

theorem reverse_path {a b : Rows n}
    (transpose : ∀ x y, Edge a x y ↔ Edge b y x)
    {x y : Fin n} (path : Path (Edge a) x y) : Path (Edge b) y x := by
  induction path with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons ((transpose _ _).1 e) (.nil _))

private def Closed (rows : Rows n) (u : Fin n → Bool) (s : State n) : Prop :=
  ∀ x y, u x = true → Seen s x → Edge rows x y → Seen s y

private theorem through_path {rows : Rows n} {u : Fin n → Bool} {s : State n}
    (forward : ∀ x y, u x = true → Edge rows x y → u y = true)
    (closed : Closed rows u s) {x y : Fin n} (path : Path (Edge rows) x y)
    (active : u x = true) (seen : Seen s x) : Seen s y := by
  induction path with
  | nil => exact seen
  | cons edge _ ih => exact ih (forward _ _ active edge) (closed _ _ active seen edge)

/-- Among the unfinished vertices in a forward-closed set, the first vertex
in reverse finishing order reaches each unfinished vertex that reaches it. -/
theorem Trace.first_reaches {rows : Rows n} {tag : Nat}
    {s out : State n} {todo post : List (Fin n)}
    (t : Trace rows tag s todo out post) (u : Fin n → Bool)
    (forward : ∀ x y, u x = true → Edge rows x y → u y = true)
    (closed : Closed rows u s) {r y : Fin n}
    (first : post.find? u = some r) (new : y ∈ post) (inU : u y = true)
    (back : Path (Edge rows) y r) : Path (Edge rows) r y := by
  induction t with
  | nil => simp at first
  | skip _ _ ih => exact ih closed first new
  | @visit s mid out x xs cp rp fresh child rest ihc ihr =>
    have closedMid : Closed rows u (leave mid x) := by
      intro a b inSet wasSeen e
      change Seen mid a at wasSeen
      change Seen mid b
      by_cases old : Seen s a
      · exact child.seen_mono ((seen_enter _ _ _ _).2 (.inr (closed _ _ inSet old e)))
      by_cases atRoot : x = a
      · exact child.tasks (atRoot ▸ e : Edge rows x b)
      have newChild : a ∈ cp := (child.post_mem a).2
        ⟨wasSeen, fun seen => ((seen_enter s x a tag).1 seen).elim atRoot old⟩
      exact child.new_closed newChild e
    rw [List.find?_append] at first
    cases restFirst : rp.find? u with
    | some z =>
      simp only [restFirst, Option.or, Option.some.injEq] at first
      subst z
      have restNew : y ∈ rp := by
        rcases List.mem_append.mp new with later | early
        · exact later
        have seenY : Seen (leave mid x) y := by
          rcases List.mem_cons.mp early with rfl | inside
          · exact child.seen_mono ((seen_enter _ _ _ _).2 (.inl rfl))
          · exact ((child.post_mem y).1 inside).1
        have seenR := through_path forward closedMid back inU seenY
        exact (((rest.post_mem r).1 (List.mem_of_find?_eq_some restFirst)).2 seenR).elim
      exact ihr closedMid restFirst restNew
    | none =>
      simp only [restFirst, Option.or] at first
      have early : y ∈ x :: cp := by
        rcases List.mem_append.mp new with later | h
        · exact (List.find?_eq_none.mp restFirst y later inU).elim
        · exact h
      rw [List.find?_cons] at first
      cases hx : u x with
      | true =>
        simp only [hx, Option.some.injEq] at first
        subst r
        rcases List.mem_cons.mp early with rfl | inside
        · exact .nil _
        · obtain ⟨a, mem, path⟩ := child.reachable inside
          exact .cons mem path
      | false =>
        simp only [hx] at first
        have inside : y ∈ cp := by
          rcases List.mem_cons.mp early with rfl | inside
          · simp [hx] at inU
          · exact inside
        have closedEnter : Closed rows u (enter s x tag) := by
          intro a b inSet seen e
          rcases (seen_enter _ _ _ _).1 seen with rfl | old
          · simp [hx] at inSet
          · exact (seen_enter _ _ _ _).2 (.inr (closed _ _ inSet old e))
        exact ihc closedEnter first inside

theorem firstOrder_reaches (rows : Rows n) (u : Fin n → Bool)
    (forward : ∀ x y, u x = true → Edge rows x y → u y = true)
    {r y : Fin n} (first : (firstOrder rows).find? u = some r)
    (inU : u y = true) (back : Path (Edge rows) y r) : Path (Edge rows) r y :=
  Trace.first_reaches (order_trace rows) u forward (by simp [Closed, Seen]) first
    (mem_firstOrder rows y) inU back

structure Partition (n : Nat) where
  search : State n
  rootsRev : List (Fin n)
  count : Nat

def blank (n : Nat) : Partition n := ⟨empty n, [], 0⟩

def addRoot (rows : Rows n) (fuel : Nat) (p : Partition n) (x : Fin n) : Partition n :=
  ⟨scan rows p.count fuel p.search [x], x :: p.rootsRev, p.count + 1⟩

def step (rows : Rows n) (fuel : Nat) (p : Partition n) (x : Fin n) : Partition n :=
  if p.search.owner.get x = none then addRoot rows fuel p x else p

def partition (rows transpose : Rows n) : Partition n :=
  (firstOrder transpose).foldl (step rows (budget rows)) (blank n)

def Partition.roots (p : Partition n) : List (Fin n) := p.rootsRev.reverse

theorem roots_addRoot (rows : Rows n) (fuel : Nat) (p : Partition n) (x : Fin n) :
    (addRoot rows fuel p x).roots = p.roots ++ [x] := by
  simp [addRoot, Partition.roots]

section Invariant

variable {rows transpose : Rows n}

structure Valid (rows : Rows n) (p : Partition n) : Prop where
  size : p.roots.length = p.count
  connected : ∀ x k, p.search.owner.get x = some k →
      ∃ h : k < p.roots.length,
        Path (Edge rows) x p.roots[k] ∧ Path (Edge rows) p.roots[k] x
  root : ∀ k (h : k < p.roots.length), p.search.owner.get p.roots[k] = some k
  order : ∀ x y k, Edge rows x y → p.search.owner.get x = some k →
      ∃ j, p.search.owner.get y = some j ∧ j ≤ k

theorem blank_valid (rows : Rows n) : Valid rows (blank n) := by
  constructor <;> simp [blank, Partition.roots]

private theorem active_eq (s : State n) (x : Fin n) :
    (s.owner.get x).isNone = true ↔ s.owner.get x = none := by
  cases s.owner.get x <;> simp

theorem addRoot_valid (mirror : ∀ x y, Edge rows x y ↔ Edge transpose y x)
    {p : Partition n} (valid : Valid rows p) {root : Fin n}
    (first : (firstOrder transpose).find? (fun x => (p.search.owner.get x).isNone) = some root) :
    Valid rows (addRoot rows (budget rows) p root) := by
  let q := addRoot rows (budget rows) p root
  have fresh : p.search.owner.get root = none :=
    (active_eq _ _).1 (List.find?_some (p := fun x => (p.search.owner.get x).isNone) first)
  obtain ⟨post, trace⟩ := budget_trace rows p.count p.search [root] (by simp)
  change Trace rows p.count p.search [root] q.search post at trace
  have newRoot : root ∈ post := (trace.post_mem root).2 ⟨trace.tasks (by simp), fun h => h fresh⟩
  have rootAt : q.search.owner.get root = some p.count := trace.tagged newRoot
  have rootList : q.roots = p.roots ++ [root] := roots_addRoot _ _ _ _
  have own_class {x k} (now : q.search.owner.get x = some k) :
      p.search.owner.get x = some k ∨ (x ∈ post ∧ k = p.count) := by
    cases was : p.search.owner.get x with
    | none =>
      have newX : x ∈ post := (trace.post_mem x).2 ⟨by simp [Seen, now], fun h => h was⟩
      have tag := trace.tagged newX
      rw [now, Option.some.injEq] at tag
      exact .inr ⟨newX, tag⟩
    | some j =>
      have keep := trace.retain was
      rw [now, Option.some.injEq] at keep
      exact .inl (by simp [keep])
  have forward : ∀ x y, (p.search.owner.get x).isNone = true →
      Edge transpose x y → (p.search.owner.get y).isNone = true := by
    intro x y openX arc
    rw [active_eq] at openX ⊢
    cases ownY : p.search.owner.get y with
    | none => rfl
    | some k =>
      obtain ⟨j, ownX, _⟩ := valid.order y x k ((mirror _ _).2 arc) ownY
      rw [openX] at ownX
      contradiction
  have paths {x} (newX : x ∈ post) : Path (Edge rows) x root ∧ Path (Edge rows) root x := by
    obtain ⟨r, mem, path⟩ := trace.reachable newX
    have eq : r = root := List.mem_singleton.mp mem
    subst r
    have transBack := reverse_path mirror path
    have inU : (p.search.owner.get x).isNone = true :=
      (active_eq _ _).2 (Classical.not_not.mp ((trace.post_mem x).1 newX).2)
    have transThere := firstOrder_reaches transpose _ forward first inU transBack
    exact ⟨reverse_path (fun x y => (mirror y x).symm) transThere, path⟩
  have oldSize := valid.size
  have atOld {k : Nat} (h : k < p.roots.length) (hq : k < q.roots.length) :
      q.roots[k] = p.roots[k] := by
    simp [rootList, List.getElem_append_left h]
  have atNew (h : p.count < q.roots.length) : q.roots[p.count] = root := by
    have lower : p.roots.length ≤ p.count := valid.size.le
    have idx : p.count - p.roots.length = 0 := by omega
    simp [rootList, List.getElem_append_right lower, idx]
  have size : q.roots.length = p.count + 1 := by simp [rootList, valid.size]
  change Valid rows q
  refine ⟨size, ?_, ?_, ?_⟩
  · intro x k now
    rcases own_class now with old | ⟨newX, rfl⟩
    · obtain ⟨h, there, back⟩ := valid.connected x k old
      have hq : k < q.roots.length := by omega
      exact ⟨hq, by rw [atOld h hq]; exact ⟨there, back⟩⟩
    · have hq : p.count < q.roots.length := by omega
      exact ⟨hq, by rw [atNew hq]; exact paths newX⟩
  · intro k h
    by_cases old : k < p.roots.length
    · rw [atOld old h]
      exact trace.retain (valid.root k old)
    · have eq : k = p.count := by omega
      subst k
      rw [atNew h]
      exact rootAt
  · intro x y k edge now
    rcases own_class now with old | ⟨newX, rfl⟩
    · obtain ⟨j, own, bound⟩ := valid.order x y k edge old
      exact ⟨j, trace.retain own, bound⟩
    · have seenY := trace.new_closed newX edge
      cases h : q.search.owner.get y with
      | none => exact (seenY h).elim
      | some j =>
        refine ⟨j, rfl, ?_⟩
        rcases own_class h with old | ⟨_, same⟩
        · obtain ⟨bound, _⟩ := valid.connected y j old
          omega
        · omega

private theorem step_mono (rows : Rows n) (p : Partition n) (x y : Fin n) :
    Seen p.search y → Seen (step rows (budget rows) p x).search y := by
  intro old
  unfold step
  split
  · obtain ⟨_, trace⟩ := budget_trace rows p.count p.search [x] (by simp)
    exact trace.seen_mono old
  · exact old

private theorem step_seen (rows : Rows n) (p : Partition n) (x : Fin n) :
    Seen (step rows (budget rows) p x).search x := by
  unfold step
  split
  · obtain ⟨_, trace⟩ := budget_trace rows p.count p.search [x] (by simp)
    exact trace.tasks (by simp)
  · assumption

private theorem fold_valid (mirror : ∀ x y, Edge rows x y ↔ Edge transpose y x)
    (earlierRoots todo : List (Fin n)) (p : Partition n)
    (order : firstOrder transpose = earlierRoots ++ todo)
    (seen : ∀ x ∈ earlierRoots, Seen p.search x) (valid : Valid rows p) :
    Valid rows (todo.foldl (step rows (budget rows)) p) ∧
      ∀ x ∈ firstOrder transpose, Seen (todo.foldl (step rows (budget rows)) p).search x := by
  induction todo generalizing p earlierRoots with
  | nil =>
    exact ⟨valid, by simpa [order] using seen⟩
  | cons x xs ih =>
    let q := step rows (budget rows) p x
    have nextOrder : firstOrder transpose = (earlierRoots ++ [x]) ++ xs := by
      simp [order]
    have nextSeen : ∀ y ∈ earlierRoots ++ [x], Seen q.search y := by
      intro y mem
      rcases List.mem_append.mp mem with earlier | same
      · exact step_mono _ _ _ _ (seen y earlier)
      · have eq : y = x := List.mem_singleton.mp same
        subst y
        exact step_seen _ _ _
    have nextValid : Valid rows q := by
      unfold q step
      by_cases fresh : p.search.owner.get x = none
      · rw [ite_eq_left fresh]
        apply addRoot_valid mirror valid
        rw [order, List.find?_append]
        have earlierRootsNone : (earlierRoots.find? (fun y => (p.search.owner.get y).isNone)) = none :=
          List.find?_eq_none.mpr (fun y mem act => seen y mem ((active_eq _ _).1 act))
        simp [earlierRootsNone, fresh]
      · simpa [fresh] using valid
    exact ih (earlierRoots ++ [x]) q nextOrder nextSeen nextValid

theorem partition_valid (mirror : ∀ x y, Edge rows x y ↔ Edge transpose y x) :
    Valid rows (partition rows transpose) :=
  (fold_valid mirror [] (firstOrder transpose) (blank n) rfl (by simp) (blank_valid rows)).1

theorem partition_seen (mirror : ∀ x y, Edge rows x y ↔ Edge transpose y x) (x : Fin n) :
    Seen (partition rows transpose).search x :=
  (fold_valid mirror [] (firstOrder transpose) (blank n) rfl (by simp) (blank_valid rows)).2
    x (mem_firstOrder transpose x)

end Invariant

structure Components (n : Nat) where
  c : Nat
  owner : Vector (Fin c) n
  roots : Vector (Fin n) c

structure Components.Valid (rows : Rows n) (p : Components n) : Prop where
  root : ∀ k, p.owner.get (p.roots.get k) = k
  there : ∀ x, Path (Edge rows) x (p.roots.get (p.owner.get x))
  back : ∀ x, Path (Edge rows) (p.roots.get (p.owner.get x)) x
  sinkFirst : ∀ {x y}, Edge rows x y → p.owner.get x ≠ p.owner.get y →
    p.owner.get y < p.owner.get x

section Result

variable {rows transpose : Rows n}

private def ownerAt (p : Partition n) (valid : Valid rows p) (x : Fin n)
    (seen : Seen p.search x) : Fin p.count :=
  match h : p.search.owner.get x with
  | none => (seen h).elim
  | some k => ⟨k, by
      obtain ⟨bound, _⟩ := valid.connected x k h
      exact valid.size ▸ bound⟩

private theorem ownerAt_read (p : Partition n) (valid : Valid rows p) (x : Fin n)
    (seen : Seen p.search x) :
    p.search.owner.get x = some (ownerAt p valid x seen).val := by
  unfold ownerAt
  split
  · rename_i h
    exact (seen h).elim
  · assumption

private def pack (p : Partition n) (valid : Valid rows p) (seen : ∀ x, Seen p.search x) :
    Components n where
  c := p.count
  owner := Vector.ofFn (fun x => ownerAt p valid x (seen x))
  roots := ⟨p.roots.toArray, by simpa using valid.size⟩

private theorem pack_owner (p : Partition n) (valid : Valid rows p) (seen : ∀ x, Seen p.search x)
    (x : Fin n) : p.search.owner.get x = some ((pack p valid seen).owner.get x).val := by
  change p.search.owner.get x = some (Vector.ofFn (fun x => ownerAt p valid x (seen x)))[x.val].val
  simpa only [Vector.getElem_ofFn] using ownerAt_read p valid x (seen x)

private theorem pack_roots (p : Partition n) (valid : Valid rows p) (seen : ∀ x, Seen p.search x)
    (k : Fin p.count) :
    (pack p valid seen).roots.get k = p.roots[k.val]'(valid.size.symm ▸ k.isLt) := by
  change p.roots.toArray[k.val]'(by simpa using (valid.size.symm ▸ k.isLt : k.val < p.roots.length)) = _
  rw [List.getElem_toArray]

def components (rows transpose : Rows n) (mirror : ∀ x y, Edge rows x y ↔ Edge transpose y x) :
    Components n :=
  let p := partition rows transpose
  pack p (partition_valid mirror) (partition_seen mirror)

private theorem pack_valid (p : Partition n) (valid : Valid rows p)
    (seen : ∀ x, Seen p.search x) : (pack p valid seen).Valid rows := by
  let q := pack p valid seen
  have owner := pack_owner p valid seen
  have roots := pack_roots p valid seen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    change q.owner.get (q.roots.get k) = k
    apply Fin.ext
    have gh := owner (q.roots.get k)
    have h := valid.root k.val (valid.size.symm ▸ k.isLt)
    rw [← roots k, gh] at h
    exact Option.some.inj h
  · intro x
    change Path (Edge rows) x (q.roots.get (q.owner.get x))
    obtain ⟨_, path, _⟩ := valid.connected x (q.owner.get x).val (owner x)
    rw [show q.roots.get (q.owner.get x) = p.roots[(q.owner.get x).val]'((valid.size.symm ▸ (q.owner.get x).isLt)) from roots _]
    exact path
  · intro x
    change Path (Edge rows) (q.roots.get (q.owner.get x)) x
    obtain ⟨_, _, path⟩ := valid.connected x (q.owner.get x).val (owner x)
    rw [show q.roots.get (q.owner.get x) = p.roots[(q.owner.get x).val]'((valid.size.symm ▸ (q.owner.get x).isLt)) from roots _]
    exact path
  · intro x y edge diff
    change (q.owner.get y).val < (q.owner.get x).val
    obtain ⟨j, hy, le⟩ := valid.order x y (q.owner.get x).val edge (owner x)
    rw [owner y, Option.some.injEq] at hy
    subst j
    exact lt_of_le_of_ne le (fun eq => diff (Fin.ext eq.symm))

theorem components_valid (mirror : ∀ x y, Edge rows x y ↔ Edge transpose y x) :
    (components rows transpose mirror).Valid rows :=
  pack_valid _ (partition_valid mirror) (partition_seen mirror)

theorem Components.Valid.same_iff_mutual {q : Components n} (good : q.Valid rows) (x y : Fin n) :
    q.owner.get x = q.owner.get y ↔
      Path (Edge rows) x y ∧ Path (Edge rows) y x := by
  constructor
  · intro same
    exact ⟨(good.there x).append (same ▸ good.back y),
      (good.there y).append (same.symm ▸ good.back x)⟩
  · rintro ⟨there, back⟩
    have lower {a b : Fin n} (path : Path (Edge rows) a b) : q.owner.get b ≤ q.owner.get a := by
      induction path with
      | nil => exact le_rfl
      | @cons a b c e _ ih =>
        by_cases same : q.owner.get a = q.owner.get b
        · simpa only [same] using ih
        · exact ih.trans (good.sinkFirst e same).le
    exact le_antisymm (lower back) (lower there)

end Result

/-- Work charged by the actual fold on the finishing order. Each root
candidate is checked once, and each fresh candidate starts one DFS. -/
def labelWork (rows : Rows n) (fuel : Nat) : List (Fin n) → Partition n → Nat
  | [], _ => 0
  | x :: xs, p =>
    1 + (if p.search.owner.get x = none then scanWork rows p.count fuel p.search [x] + 1 else 0) +
      labelWork rows fuel xs (step rows fuel p x)

theorem labelWork_le (rows : Rows n) (todo : List (Fin n)) (p : Partition n) :
    mass rows (todo.foldl (step rows (budget rows)) p).search +
      labelWork rows (budget rows) todo p ≤ mass rows p.search + 3 * todo.length := by
  induction todo generalizing p with
  | nil => simp [labelWork]
  | cons x xs ih =>
    let q := step rows (budget rows) p x
    have tailBound := ih q
    change mass rows (xs.foldl (step rows (budget rows)) q).search +
      labelWork rows (budget rows) xs q ≤ mass rows q.search + 3 * xs.length at tailBound
    by_cases fresh : p.search.owner.get x = none
    · have debit := budget_work_balance rows p.count p.search [x] (by simp)
      simp only [List.length_singleton] at debit
      have transition : q.search = scan rows p.count (budget rows) p.search [x] := by
        simp [q, step, fresh, addRoot]
      rw [← transition] at debit
      simp only [List.foldl_cons, labelWork, ite_eq_left fresh, List.length_cons]
      change mass rows (xs.foldl (step rows (budget rows)) q).search +
        (1 + (scanWork rows p.count (budget rows) p.search [x] + 1) +
          labelWork rows (budget rows) xs q) ≤ mass rows p.search + 3 * (xs.length + 1)
      omega
    · have transition : q.search = p.search := by simp [q, step, fresh]
      rw [transition] at tailBound
      simp only [List.foldl_cons, labelWork, ite_eq_right fresh, Nat.add_zero, List.length_cons]
      change mass rows (xs.foldl (step rows (budget rows)) q).search +
        (1 + labelWork rows (budget rows) xs q) ≤ mass rows p.search + 3 * (xs.length + 1)
      omega

def traversalWork (rows transpose : Rows n) : Nat :=
  scanWork transpose 0 (budget transpose) (empty n) (List.finRange n) +
    labelWork rows (budget rows) (firstOrder transpose) (blank n)

theorem traversalWork_le (rows transpose : Rows n) :
    traversalWork rows transpose ≤
      (∑ x : Fin n, (rows.get x).length) + (∑ x : Fin n, (transpose.get x).length) + 6 * n := by
  have first := budget_work_balance transpose 0 (empty n) (List.finRange n) (by simp)
  have second := labelWork_le rows (firstOrder transpose) (blank n)
  rw [firstOrder_length] at second
  simp only [List.length_finRange, empty_mass] at first
  change _ + _ ≤ mass rows (empty n) + 3 * n at second
  rw [empty_mass] at second
  unfold traversalWork
  omega

end UndirectedSSSP.NativeSCC
