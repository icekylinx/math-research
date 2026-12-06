import RankedUnionFind
import MarkTree
import Bottleneck
import NativeSCC
import BarrierOrder

/-! Build a native threshold merge forest from the attained links in order.
The ranked representative table and the immutable named trees are separate. -/
namespace UndirectedSSSP.NativeMergeHierarchy

open Bottleneck (Path)
open scoped NNReal

variable {n : Nat} {I W : Type*}

abbrev UF (n : Nat) := RankedUnionFind.State n

private def leader (f : UF n) (x : Fin n) : Fin n :=
  (RankedUnionFind.path f.raw f.valid x).root

private theorem climb_root {f : RankedUnionFind.Raw n} {x : Fin n}
    (p : RankedUnionFind.Climb f x) : RankedUnionFind.father f p.root = p.root := by
  induction p with
  | done _ h => exact h
  | next _ _ _ ih => exact ih

private theorem leader_root (f : UF n) (x : Fin n) :
    RankedUnionFind.father f.raw (leader f x) = leader f x :=
  climb_root _

private theorem leader_self (f : UF n) {x : Fin n} (h : RankedUnionFind.father f.raw x = x) :
    leader f x = x := by
  unfold leader
  rw [RankedUnionFind.path]
  simp [h, RankedUnionFind.Climb.root]

private theorem leader_parent (f : UF n) (x : Fin n) :
    leader f (RankedUnionFind.father f.raw x) = leader f x := by
  by_cases h : RankedUnionFind.father f.raw x = x
  · rw [h]
  · conv_rhs => unfold leader; rw [RankedUnionFind.path]
    simp [h, RankedUnionFind.Climb.root, leader]

private theorem climb_constant {f : RankedUnionFind.Raw n} {x : Fin n}
    (p : RankedUnionFind.Climb f x) (value : Fin n → α)
    (constant : ∀ z, value (RankedUnionFind.father f z) = value z) :
    value p.root = value x := by
  induction p with
  | done _ _ => rfl
  | next v _ _ ih => exact ih.trans (constant v)

private theorem climb_members {f : UF n} {x : Fin n}
    (p : RankedUnionFind.Climb f.raw x) (z : Fin n) (mem : z ∈ p.nodes) :
    leader f z = p.root := by
  induction p with
  | done _ _ => simp [RankedUnionFind.Climb.nodes] at mem
  | next v _ p ih =>
    rcases List.mem_cons.1 mem with rfl | later
    · have h := climb_constant p (leader f) (leader_parent f)
      rw [leader_self f (climb_root p),leader_parent f] at h
      exact h.symm
    · exact ih later

private theorem find_read (f : UF n) (x : Fin n) :
    (RankedUnionFind.search f x).root = leader f x := rfl

private theorem find_keeps (f : UF n) (x y : Fin n) :
    leader (RankedUnionFind.search f x).state y = leader f y := by
  let walk := RankedUnionFind.path f.raw f.valid x
  let after := (RankedUnionFind.search f x).state
  have step (z : Fin n) :
      leader f (RankedUnionFind.father after.raw z) = leader f z := by
    change leader f (RankedUnionFind.father (RankedUnionFind.flatten f.raw walk) z) = _
    rw [RankedUnionFind.after_compression]
    split
    · rename_i on
      rw [climb_members walk z on,leader_self f (climb_root walk)]
    · exact leader_parent f _
  have fixed : leader f (leader after y) = leader after y := by
    apply leader_self
    have root := leader_root after y
    change RankedUnionFind.father (RankedUnionFind.flatten f.raw walk) (leader after y) = leader after y at root
    rw [RankedUnionFind.after_compression] at root
    split at root
    · exact root ▸ climb_root walk
    · exact root
  have keep := climb_constant (RankedUnionFind.path after.raw after.valid y) (leader f) step
  exact fixed.symm.trans keep

private theorem retainedRoot (f : UF n) (x r : Fin n)
    (old : RankedUnionFind.father f.raw r = r) :
    RankedUnionFind.father (RankedUnionFind.search f x).state.raw r = r := by
  rw [← leader_self f old, ← find_keeps f x r]
  exact leader_root _ _

private def attach (f : UF n) (loser winner : Fin n) (different : loser ≠ winner)
    (loserRoot : RankedUnionFind.father f.raw loser = loser)
    (winnerRoot : RankedUnionFind.father f.raw winner = winner)
    (ordered : RankedUnionFind.rank f.raw loser ≤ RankedUnionFind.rank f.raw winner) : UF n :=
  ⟨RankedUnionFind.attach f.raw loser winner,
    RankedUnionFind.attach_valid f.raw f.valid loser winner different loserRoot winnerRoot ordered⟩

private theorem attach_father (f : RankedUnionFind.Raw n) (loser winner z : Fin n) :
    RankedUnionFind.father (RankedUnionFind.attach f loser winner) z =
      if z = loser then winner else RankedUnionFind.father f z := by
  change (f.parent.set loser.val winner loser.isLt)[z.val] = _
  simp only [Vector.getElem_set, Fin.val_inj, eq_comm (a := loser)]
  rfl

private theorem attach_leader (f : UF n) (loser winner : Fin n) (different : loser ≠ winner)
    (loserRoot : RankedUnionFind.father f.raw loser = loser)
    (winnerRoot : RankedUnionFind.father f.raw winner = winner)
    (ordered : RankedUnionFind.rank f.raw loser ≤ RankedUnionFind.rank f.raw winner) (x : Fin n) :
    leader (attach f loser winner different loserRoot winnerRoot ordered) x =
      if leader f x = loser then winner else leader f x := by
  let out := attach f loser winner different loserRoot winnerRoot ordered
  let renumber := fun z => if leader f z = loser then winner else leader f z
  have read (z : Fin n) : RankedUnionFind.father out.raw z =
      if z = loser then winner else RankedUnionFind.father f.raw z := attach_father _ _ _ _
  have honest (z : Fin n) : renumber (RankedUnionFind.father out.raw z) = renumber z := by
    rw [read]
    by_cases h : z = loser
    · subst z
      simp [renumber,leader_self _ loserRoot,leader_self _ winnerRoot,Ne.symm different]
    · rw [ite_eq_right h]
      simp only [renumber, leader_parent]
  have root : renumber (leader out x) = leader out x := by
    have target := leader_root out x
    rw [read] at target
    split at target
    · rename_i h
      exact (different (h.symm.trans target.symm)).elim
    · rename_i h
      simp [renumber, leader_self _ target, h]
  exact root.symm.trans (climb_constant (RankedUnionFind.path out.raw out.valid x) renumber honest)

structure Link (n : Nat) (I W : Type*) where
  tail : Fin n
  head : Fin n
  id : I
  height : W
  deriving Repr

inductive Tree (n : Nat) (I W : Type*)
  | leaf (site : Fin n)
  | join (left : Tree n I W) (link : Link n I W) (right : Tree n I W)
  deriving Repr

def Tree.leaves : Tree n I W → List (Fin n)
  | .leaf x => [x]
  | .join l _ r => l.leaves ++ r.leaves

def Tree.links : Tree n I W → List (Link n I W)
  | .leaf _ => []
  | .join l e r => e :: (l.links ++ r.links)

def Tree.erase (mark : Fin n → Bool) : Tree n I W → MarkTree.Tree W
  | .leaf x => .vertex (mark x)
  | .join l e r => .join (l.erase mark) e.height (r.erase mark)

def Tree.name (mark : Fin n → Bool) : (t : Tree n I W) → MarkTree.Site (t.erase mark) → Fin n
  | .leaf x, .vertex _ => x
  | .join l _ _, .left q => l.name mark q
  | .join _ _ r, .right q => r.name mark q

theorem Tree.name_mem (mark : Fin n → Bool) (t : Tree n I W) (q : MarkTree.Site (t.erase mark)) :
    t.name mark q ∈ t.leaves := by
  induction t with
  | leaf x => cases q; simp [Tree.name, Tree.leaves]
  | join l e r il ir =>
    cases q with
    | left q => exact List.mem_append_left _ (il q)
    | right q => exact List.mem_append_right _ (ir q)

theorem Tree.name_surj (mark : Fin n → Bool) (t : Tree n I W) {x : Fin n} (mem : x ∈ t.leaves) :
    ∃ q, t.name mark q = x := by
  induction t with
  | leaf y => exact ⟨.vertex _, List.mem_singleton.1 mem |>.symm⟩
  | join l e r il ir =>
    rcases List.mem_append.1 mem with left | right
    · obtain ⟨q,atQ⟩ := il left
      exact ⟨.left q,atQ⟩
    · obtain ⟨q,atQ⟩ := ir right
      exact ⟨.right q,atQ⟩

theorem Tree.name_injective (mark : Fin n → Bool) (t : Tree n I W) (unique : t.leaves.Nodup) :
    Function.Injective (t.name mark) := by
  induction t with
  | leaf x => intro a b _; cases a; cases b; rfl
  | join l e r il ir =>
    obtain ⟨ul,ur,separate⟩ := List.nodup_append.1 unique
    intro a b eq
    cases a with
    | left a =>
      cases b with
      | left b => exact congrArg MarkTree.Site.left (il ul eq)
      | right b => exact (separate _ (l.name_mem mark a) _ (r.name_mem mark b) eq).elim
    | right a =>
      cases b with
      | left b => exact (separate _ (l.name_mem mark b) _ (r.name_mem mark a) eq.symm).elim
      | right b => exact congrArg MarkTree.Site.right (ir ur eq)

structure State (n : Nat) (I W : Type*) where
  uf : UF n
  trees : Vector (Option (Tree n I W)) n

def initial (n : Nat) : State n I W :=
  ⟨⟨RankedUnionFind.empty n,RankedUnionFind.initial n⟩,Vector.ofFn (fun x => some (.leaf x))⟩

private def put (trees : Vector (Option (Tree n I W)) n) (x : Fin n) (v : Option (Tree n I W)) :=
  trees.set x.val v x.isLt

private theorem put_read (trees : Vector (Option (Tree n I W)) n) (x y : Fin n)
    (v : Option (Tree n I W)) : (put trees x v).get y = if x = y then v else trees.get y := by
  change (trees.set x.val v x.isLt)[y.val] = _
  simp only [Vector.getElem_set,Fin.val_inj]
  rfl

def State.compress (s : State n I W) (f : UF n) : State n I W := { s with uf := f }

private def commit (s : State n I W) (a b : Fin n) (e : Link n I W) (f : UF n)
    (different : a ≠ b) (rootA : RankedUnionFind.father f.raw a = a)
    (rootB : RankedUnionFind.father f.raw b = b) (l r : Tree n I W) : State n I W :=
  let t := Tree.join l e r
  if low : RankedUnionFind.rank f.raw a ≤ RankedUnionFind.rank f.raw b then
    ⟨attach f a b different rootA rootB low, put (put s.trees a none) b (some t)⟩
  else
    ⟨attach f b a (Ne.symm different) rootB rootA (le_of_lt (lt_of_not_ge low)),
      put (put s.trees b none) a (some t)⟩

def step (s : State n I W) (e : Link n I W) : State n I W :=
  let a := RankedUnionFind.search s.uf e.tail
  let b := RankedUnionFind.search a.state e.head
  if same : a.root = b.root then s.compress b.state
  else match s.trees.get a.root, s.trees.get b.root with
    | some l, some r => commit s a.root b.root e b.state same
        (retainedRoot a.state e.head a.root a.isRoot) b.isRoot l r
    | _, _ => s.compress b.state

def build (es : List (Link n I W)) : State n I W :=
  es.foldl step (initial n)

/-- The executable merge step, returning the parent arcs actually read by
its two fully compressing finds. The immutable tree record is changed once. -/
def measuredStep (s : State n I W) (e : Link n I W) : State n I W × Nat :=
  let a := RankedUnionFind.search s.uf e.tail
  let b := RankedUnionFind.search a.state e.head
  let next := if same : a.root=b.root then s.compress b.state
    else match s.trees.get a.root,s.trees.get b.root with
      | some l,some r => commit s a.root b.root e b.state same
          (retainedRoot a.state e.head a.root a.isRoot) b.isRoot l r
      | _,_ => s.compress b.state
  (next,a.hops+b.hops)

theorem measuredStep_exact (s : State n I W) (e : Link n I W) : (measuredStep s e).1=step s e := rfl

def owns (s : State n I W) (r x : Fin n) : Prop :=
  ∃ t, s.trees.get r = some t ∧ x ∈ t.leaves

def Tree.Joined : Tree n I W → Prop
  | .leaf _ => True
  | .join l e r => e.tail ∈ l.leaves ∧ e.head ∈ r.leaves ∧ l.Joined ∧ r.Joined

structure Valid (s : State n I W) : Prop where
  cells : ∀ r x, owns s r x ↔ leader s.uf x = r
  unique : ∀ r t, s.trees.get r = some t → t.leaves.Nodup
  joined : ∀ r t, s.trees.get r = some t → t.Joined

private theorem owns_read {s : State n I W} {r x : Fin n} {t : Tree n I W}
    (read : s.trees.get r = some t) : owns s r x ↔ x ∈ t.leaves := by
  simp [owns,read]

theorem initial_valid (n : Nat) : Valid (initial n : State n I W) := by
  have root (x : Fin n) : leader (initial n : State n I W).uf x = x := by
    apply leader_self
    exact Vector.getElem_ofFn x.isLt
  have read (x : Fin n) : (initial n : State n I W).trees.get x = some (.leaf x) :=
    Vector.getElem_ofFn x.isLt
  refine ⟨?_,?_,?_⟩
  · intro r x
    rw [owns_read (read r),root]
    exact List.mem_singleton
  · intro r t h
    rw [read r] at h
    cases h
    simp [Tree.leaves]
  · intro r t h
    rw [read r] at h
    cases h
    trivial

private def rename (f : Fin n → Fin n) (loser winner x : Fin n) : Fin n :=
  if f x = loser then winner else f x

private inductive Change (s : State n I W) (e : Link n I W) (out : State n I W) : Prop
  | idle (same : leader s.uf e.tail = leader s.uf e.head)
      (trees : out.trees = s.trees) (leaders : ∀ x, leader out.uf x = leader s.uf x)
  | fuse {l r : Tree n I W} {loser winner : Fin n}
      (left : s.trees.get (leader s.uf e.tail) = some l)
      (right : s.trees.get (leader s.uf e.head) = some r)
      (distinct : loser ≠ winner)
      (orient : (loser = leader s.uf e.tail ∧ winner = leader s.uf e.head) ∨
        (loser = leader s.uf e.head ∧ winner = leader s.uf e.tail))
      (trees : out.trees = put (put s.trees loser none) winner (some (.join l e r)))
      (leaders : ∀ x, leader out.uf x = rename (leader s.uf) loser winner x)

private theorem step_change (s : State n I W) (valid : Valid s) (e : Link n I W) :
    Change s e (step s e) := by
  let a := RankedUnionFind.search s.uf e.tail
  let b := RankedUnionFind.search a.state e.head
  have atA : a.root = leader s.uf e.tail := rfl
  have atB : b.root = leader s.uf e.head := find_keeps s.uf e.tail e.head
  have keep (x : Fin n) : leader b.state x = leader s.uf x :=
    (find_keeps a.state e.head x).trans (find_keeps s.uf e.tail x)
  by_cases same : a.root = b.root
  · have eq : step s e = s.compress b.state := by
      unfold step
      change (if h : a.root = b.root then s.compress b.state else _) = _
      rw [dite_eq_left same]
    rw [eq]
    exact .idle (atA.symm.trans (same.trans atB)) rfl keep
  · obtain ⟨l,left,_⟩ := (valid.cells a.root e.tail).2 atA.symm
    obtain ⟨r,right,_⟩ := (valid.cells b.root e.head).2 atB.symm
    have rootA := retainedRoot a.state e.head a.root a.isRoot
    have eq : step s e = commit s a.root b.root e b.state same rootA b.isRoot l r := by
      unfold step
      change (if h : a.root = b.root then s.compress b.state else
        match s.trees.get a.root,s.trees.get b.root with
        | some l, some r => commit s a.root b.root e b.state h rootA b.isRoot l r
        | _, _ => s.compress b.state) = _
      rw [dite_eq_right same,left,right]
    rw [eq]
    unfold commit
    split
    · refine .fuse (atA ▸ left) (atB ▸ right) same (.inl ⟨atA,atB⟩) rfl ?_
      intro x
      simpa only [rename,keep] using attach_leader b.state a.root b.root same rootA b.isRoot ‹_› x
    · rename_i high
      refine .fuse (atA ▸ left) (atB ▸ right) (Ne.symm same) (.inr ⟨atB,atA⟩) rfl ?_
      intro x
      simpa only [rename,keep] using
        attach_leader b.state b.root a.root (Ne.symm same) b.isRoot rootA (le_of_lt (lt_of_not_ge high)) x

private theorem fuse_valid {s out : State n I W} (good : Valid s) {e : Link n I W}
    {l r : Tree n I W} {loser winner : Fin n}
    (left : s.trees.get (leader s.uf e.tail) = some l)
    (right : s.trees.get (leader s.uf e.head) = some r)
    (different : loser ≠ winner)
    (orient : (loser = leader s.uf e.tail ∧ winner = leader s.uf e.head) ∨
      (loser = leader s.uf e.head ∧ winner = leader s.uf e.tail))
    (trees : out.trees = put (put s.trees loser none) winner (some (.join l e r)))
    (leaders : ∀ x, leader out.uf x = rename (leader s.uf) loser winner x) : Valid out := by
  have tailClass (x : Fin n) : x ∈ l.leaves ↔ leader s.uf x = leader s.uf e.tail :=
    (owns_read left).symm.trans (good.cells _ _)
  have headClass (x : Fin n) : x ∈ r.leaves ↔ leader s.uf x = leader s.uf e.head :=
    (owns_read right).symm.trans (good.cells _ _)
  have read (y : Fin n) :
      out.trees.get y = if winner = y then some (.join l e r)
        else if loser = y then none else s.trees.get y := by
    rw [trees,put_read,put_read]
  refine ⟨?_,?_,?_⟩
  · intro y x
    rw [leaders]
    by_cases win : winner = y
    · subst y
      have here : out.trees.get winner = some (.join l e r) := by simp [read]
      rw [owns_read here, Tree.leaves, List.mem_append, tailClass, headClass]
      have both : (leader s.uf x = leader s.uf e.tail ∨ leader s.uf x = leader s.uf e.head) ↔
          (leader s.uf x = loser ∨ leader s.uf x = winner) := by
        rcases orient with ⟨a,b⟩ | ⟨a,b⟩
        · rw [a,b]
        · rw [a,b,or_comm]
      rw [both,rename]
      split <;> simp_all
    · by_cases lose : loser = y
      · subst y
        have erased : out.trees.get loser = none := by simp [read,win]
        simp only [owns,erased,reduceCtorEq,false_and,exists_false,false_iff]
        unfold rename
        split
        · exact Ne.symm different
        · assumption
      · have lookup : out.trees.get y = s.trees.get y := by simp [read,win,lose]
        change (∃ t, out.trees.get y = some t ∧ x ∈ t.leaves) ↔ _
        rw [lookup]
        change owns s y x ↔ _
        rw [good.cells]
        unfold rename
        split <;> simp_all
  · intro y t h
    rw [read] at h
    split at h
    · cases h
      apply List.nodup_append.2
      refine ⟨good.unique _ _ left,good.unique _ _ right,?_⟩
      intro x xl z zr eq
      subst z
      have same := ((tailClass x).1 xl).symm.trans ((headClass x).1 zr)
      rcases orient with ⟨a,b⟩ | ⟨a,b⟩
      · exact different (a.trans (same.trans b.symm))
      · exact different (a.trans (same.symm.trans b.symm))
    · split at h
      · contradiction
      · exact good.unique _ _ h
  · intro y t h
    rw [read] at h
    split at h
    · cases h
      exact ⟨(tailClass _).2 rfl,(headClass _).2 rfl,good.joined _ _ left,good.joined _ _ right⟩
    · split at h
      · contradiction
      · exact good.joined _ _ h

theorem step_valid (s : State n I W) (good : Valid s) (e : Link n I W) : Valid (step s e) := by
  rcases step_change s good e with ⟨_,trees,leaders⟩ |
    ⟨left,right,different,orient,trees,leaders⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro r x
      rw [leaders]
      simpa only [owns,trees] using good.cells r x
    · intro r t h
      rw [trees] at h
      exact good.unique _ _ h
    · intro r t h
      rw [trees] at h
      exact good.joined _ _ h
  · exact fuse_valid good left right different orient trees leaders

theorem step_union_find (s : State n I W) (good : Valid s) (e : Link n I W) :
    (step s e).uf=(RankedUnionFind.perform s.uf (.unite e.tail e.head)).1 := by
  let a := RankedUnionFind.search s.uf e.tail
  let b := RankedUnionFind.search a.state e.head
  obtain ⟨l,left,_⟩ := (good.cells a.root e.tail).mpr rfl
  have second : leader s.uf e.head=b.root := (find_keeps s.uf e.tail e.head).symm
  obtain ⟨r,right,_⟩ := (good.cells b.root e.head).mpr second
  unfold step RankedUnionFind.perform
  dsimp only
  change (if same : a.root=b.root then s.compress b.state else
    match s.trees.get a.root,s.trees.get b.root with
    | some l,some r => commit s a.root b.root e b.state same _ _ l r
    | _,_ => s.compress b.state).uf=RankedUnionFind.link b.state a.root b.root _ _
  rw [left,right]
  by_cases same : a.root=b.root
  · simp only [dite_eq_left same,State.compress,RankedUnionFind.link]
  · simp only [dite_eq_right same,commit,RankedUnionFind.link,attach]
    split <;> rfl

theorem build_valid (es : List (Link n I W)) : Valid (build es) := by
  have loop (s : State n I W) (good : Valid s) (es : List (Link n I W)) :
      Valid (es.foldl step s) := by
    induction es generalizing s with
    | nil => exact good
    | cons e rest ih => exact ih (step s e) (step_valid s good e)
  exact loop _ (initial_valid n) es

/-- A component observation changes only the compressed parent array.
The returned root is a native integer name, and the cost counts exactly
the parent arcs read by this find. -/
def query (s : State n I W) (x : Fin n) : State n I W × (Fin n × Nat) :=
  let found := RankedUnionFind.search s.uf x
  (s.compress found.state,(found.root,found.hops))

theorem query_valid (s : State n I W) (good : Valid s) (x : Fin n) : Valid (query s x).1 := by
  refine ⟨?_,good.unique,good.joined⟩
  intro r y
  change owns s r y ↔ leader (RankedUnionFind.search s.uf x).state y=r
  rw [find_keeps]
  exact good.cells r y

theorem query_trees (s : State n I W) (x : Fin n) : (query s x).1.trees=s.trees := rfl

theorem query_keeps (s : State n I W) (x y : Fin n) :
    (query (query s x).1 y).2.1=(query s y).2.1 := find_keeps s.uf x y

theorem query_union_find (s : State n I W) (x : Fin n) :
    ((query s x).1.uf,(query s x).2.2)=RankedUnionFind.perform s.uf (.find x) := rfl

theorem query_owns (s : State n I W) (good : Valid s) (x : Fin n) :
    ∃ t,s.trees.get (query s x).2.1=some t ∧ x∈t.leaves :=
  (good.cells _ x).mpr rfl

theorem query_member (s : State n I W) (good : Valid s) (x : Fin n) (t : Tree n I W)
    (read : s.trees.get (query s x).2.1=some t) (y : Fin n) :
    y∈t.leaves ↔ (query s y).2.1=(query s x).2.1 :=
  (owns_read read).symm.trans (good.cells _ y)

/-- Cut every parent whose own height is too large. Leaf membership records
the same native names both before and after a cut. -/
def Tree.Cut (allow : W → Prop) : Tree n I W → Fin n → Fin n → Prop
  | .leaf v, x, y => x = v ∧ y = v
  | .join l e r, x, y => l.Cut allow x y ∨ r.Cut allow x y ∨
      (allow e.height ∧ x ∈ (l.leaves ++ r.leaves) ∧ y ∈ (l.leaves ++ r.leaves))

theorem Tree.cut_inside (allow : W → Prop) (t : Tree n I W) {x y : Fin n} (cut : t.Cut allow x y) :
    x ∈ t.leaves ∧ y ∈ t.leaves := by
  induction t with
  | leaf v => simpa [Tree.Cut,Tree.leaves] using cut
  | join l e r il ir =>
    rcases cut with left | right | both
    · obtain ⟨a,b⟩ := il left
      exact ⟨List.mem_append_left _ a,List.mem_append_left _ b⟩
    · obtain ⟨a,b⟩ := ir right
      exact ⟨List.mem_append_right _ a,List.mem_append_right _ b⟩
    · exact both.2

theorem Tree.cut_whole (allow : W → Prop) (t : Tree n I W)
    (small : ∀ e ∈ t.links, allow e.height) {x y : Fin n}
    (a : x ∈ t.leaves) (b : y ∈ t.leaves) : t.Cut allow x y := by
  cases t with
  | leaf v => exact ⟨List.mem_singleton.1 a,List.mem_singleton.1 b⟩
  | join l e r => exact .inr (.inr ⟨small e List.mem_cons_self,a,b⟩)

def Class (s : State n I W) (allow : W → Prop) (x y : Fin n) : Prop :=
  ∃ r t, s.trees.get r = some t ∧ t.Cut allow x y

def Arc (es : List (Link n I W)) (allow : W → Prop) (x y : Fin n) : Prop :=
  ∃ e ∈ es, allow e.height ∧ ((x = e.tail ∧ y = e.head) ∨ (x = e.head ∧ y = e.tail))

theorem Arc.symm {es : List (Link n I W)} {allow : W → Prop} {x y : Fin n}
    (arc : Arc es allow x y) : Arc es allow y x := by
  obtain ⟨e,mem,small,ends⟩ := arc
  exact ⟨e,mem,small,ends.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩

private theorem arc_old {es : List (Link n I W)} {e : Link n I W} {allow : W → Prop}
    {x y : Fin n} (arc : Arc es allow x y) : Arc (e :: es) allow x y := by
  obtain ⟨f,mem,small,ends⟩ := arc
  exact ⟨f,List.mem_cons_of_mem _ mem,small,ends⟩

private theorem arc_split {es : List (Link n I W)} {e : Link n I W} {allow : W → Prop}
    {x y : Fin n} (arc : Arc (e :: es) allow x y) :
    Arc es allow x y ∨ (allow e.height ∧ ((x=e.tail ∧ y=e.head) ∨ (x=e.head ∧ y=e.tail))) := by
  obtain ⟨f,mem,small,ends⟩ := arc
  rcases List.mem_cons.1 mem with rfl | old
  · exact .inr ⟨small,ends⟩
  · exact .inl ⟨f,old,small,ends⟩

private theorem full_class (s : State n I W) (good : Valid s) (allow : W → Prop)
    (small : ∀ r t, s.trees.get r = some t → ∀ e ∈ t.links, allow e.height) (x y : Fin n) :
    Class s allow x y ↔ leader s.uf x = leader s.uf y := by
  constructor
  · rintro ⟨r,t,read,cut⟩
    obtain ⟨a,b⟩ := t.cut_inside allow cut
    exact ((good.cells _ _).1 ⟨t,read,a⟩).trans ((good.cells _ _).1 ⟨t,read,b⟩).symm
  · intro same
    obtain ⟨t,read,left⟩ := (good.cells (leader s.uf x) x).2 rfl
    have right := (owns_read read).1 ((good.cells _ _).2 same.symm)
    exact ⟨leader s.uf x,t,read,t.cut_whole allow (small _ _ read) left right⟩

theorem query_same (s : State n I W) (good : Valid s) (x y : Fin n) :
    (query s x).2.1=(query s y).2.1 ↔ Class s (fun _ => True) x y :=
  (full_class s good (fun _ => True) (fun _ _ _ _ _ => trivial) x y).symm

private theorem rename_eq (f : Fin n → Fin n) {loser winner : Fin n}
    {x y : Fin n} (eq : rename f loser winner x = rename f loser winner y) :
    f x = f y ∨ (f x = loser ∧ f y = winner) ∨ (f y = loser ∧ f x = winner) := by
  by_cases a : f x = loser <;> by_cases b : f y = loser
  · exact .inl (a.trans b.symm)
  · have h : winner = f y := by simpa [rename,a,b] using eq
    exact .inr (.inl ⟨a,h.symm⟩)
  · exact .inr (.inr ⟨b,by simpa [rename,a,b] using eq⟩)
  · exact .inl (by simpa [rename,a,b] using eq)

private theorem rename_pair (f : Fin n → Fin n) {loser winner x y : Fin n}
    (_different : loser ≠ winner) (orient : (loser = f x ∧ winner = f y) ∨
      (loser = f y ∧ winner = f x)) : rename f loser winner x = rename f loser winner y := by
  rcases orient with ⟨a,b⟩ | ⟨a,b⟩
  · simp [rename,a.symm,b.symm]
  · simp [rename,a.symm,b.symm]

private theorem expanded_path {f g : Fin n → Fin n} {es : List (Link n I W)}
    {e : Link n I W} {allow : W → Prop} (admit : allow e.height)
    (old : ∀ x y, f x = f y ↔ Path (Arc es allow) x y)
    (rep : (f e.tail = f e.head ∧ g = f) ∨
      ∃ loser winner, loser ≠ winner ∧
        ((loser = f e.tail ∧ winner = f e.head) ∨ (loser = f e.head ∧ winner = f e.tail)) ∧
        g = rename f loser winner) (x y : Fin n) :
    g x = g y ↔ Path (Arc (e :: es) allow) x y := by
  have tag {x y} (same : f x = f y) : Path (Arc (e :: es) allow) x y :=
    ((old _ _).1 same).mono arc_old
  have direct : Arc (e :: es) allow e.tail e.head :=
    ⟨e,List.mem_cons_self,admit,.inl ⟨rfl,rfl⟩⟩
  have survives {a b} (same : f a = f b) : g a = g b := by
    rcases rep with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩
    · exact same
    · simp only [rename,same]
  have joins : g e.tail = g e.head := by
    rcases rep with ⟨same,rfl⟩ | ⟨_,_,distinct,orient,rfl⟩
    · exact same
    · exact rename_pair f distinct orient
  constructor
  · intro eq
    rcases rep with ⟨_,rfl⟩ | ⟨_,_,_,orient,rfl⟩
    · exact tag eq
    · rcases rename_eq f eq with same | ⟨hx,hy⟩ | ⟨hy,hx⟩
      · exact tag same
      · rcases orient with ⟨a,b⟩ | ⟨a,b⟩
        · exact (tag (hx.trans a)).append (.cons direct (tag (hy.trans b).symm))
        · exact (tag (hx.trans a)).append (.cons direct.symm (tag (hy.trans b).symm))
      · rcases orient with ⟨a,b⟩ | ⟨a,b⟩
        · exact (tag (hx.trans b)).append (.cons direct.symm (tag (hy.trans a).symm))
        · exact (tag (hx.trans b)).append (.cons direct (tag (hy.trans a).symm))
  · intro path
    induction path with
    | nil => rfl
    | cons edge _ ih =>
      apply Eq.trans _ ih
      rcases arc_split edge with oldArc | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact survives ((old _ _).2 (.cons oldArc (.nil _)))
      · exact joins
      · exact joins.symm

private theorem closed_fuse {s out : State n I W} {e : Link n I W}
    {l r : Tree n I W} {loser winner : Fin n} {allow : W → Prop} (shut : ¬ allow e.height)
    (left : s.trees.get (leader s.uf e.tail) = some l)
    (right : s.trees.get (leader s.uf e.head) = some r)
    (different : loser ≠ winner)
    (orient : (loser = leader s.uf e.tail ∧ winner = leader s.uf e.head) ∨
      (loser = leader s.uf e.head ∧ winner = leader s.uf e.tail))
    (trees : out.trees = put (put s.trees loser none) winner (some (.join l e r))) (x y : Fin n) :
    Class out allow x y ↔ Class s allow x y := by
  have read (z : Fin n) : out.trees.get z = if winner = z then some (.join l e r)
      else if loser = z then none else s.trees.get z := by rw [trees,put_read,put_read]
  have cut : (Tree.join l e r).Cut allow x y ↔ l.Cut allow x y ∨ r.Cut allow x y := by
    simp [Tree.Cut,shut]
  constructor
  · rintro ⟨z,t,h,inside⟩
    rw [read] at h
    split at h
    · cases h
      rcases cut.1 inside with a | b
      · exact ⟨_,_,left,a⟩
      · exact ⟨_,_,right,b⟩
    · split at h
      · contradiction
      · exact ⟨_,_,h,inside⟩
  · rintro ⟨z,t,h,inside⟩
    by_cases win : winner = z <;> by_cases lose : loser = z
    · exact (different (lose.trans win.symm)).elim
    · have tag : t = l ∨ t = r := by
        rcases orient with ⟨_,b⟩ | ⟨_,b⟩
        · right
          rw [←win,b,right] at h
          exact (Option.some.inj h).symm
        · left
          rw [←win,b,left] at h
          exact (Option.some.inj h).symm
      refine ⟨winner,.join l e r,by simp [read],cut.2 ?_⟩
      exact tag.elim (fun a => .inl (a ▸ inside)) (fun b => .inr (b ▸ inside))
    · have tag : t = l ∨ t = r := by
        rcases orient with ⟨a,_⟩ | ⟨a,_⟩
        · left
          rw [←lose,a,left] at h
          exact (Option.some.inj h).symm
        · right
          rw [←lose,a,right] at h
          exact (Option.some.inj h).symm
      refine ⟨winner,.join l e r,by simp [read],cut.2 ?_⟩
      exact tag.elim (fun a => .inl (a ▸ inside)) (fun b => .inr (b ▸ inside))
    · exact ⟨z,t,by simpa [read,win,lose] using h,inside⟩

def forest (s : State n I W) : List (Tree n I W) :=
  (List.finRange n).filterMap s.trees.get

theorem mem_forest (s : State n I W) (t : Tree n I W) :
    t ∈ forest s ↔ ∃ r, s.trees.get r = some t := by
  simp [forest,List.mem_filterMap]

theorem class_in_forest (s : State n I W) (allow : W → Prop) (x y : Fin n) :
    Class s allow x y ↔ ∃ t ∈ forest s, t.Cut allow x y := by
  constructor
  · rintro ⟨r,t,read,inside⟩
    exact ⟨t,(mem_forest _ _).2 ⟨r,read⟩,inside⟩
  · rintro ⟨t,mem,inside⟩
    obtain ⟨r,read⟩ := (mem_forest _ _).1 mem
    exact ⟨r,t,read,inside⟩

private theorem after_read {s : State n I W} (good : Valid s) (e : Link n I W)
    {a : Fin n} {t : Tree n I W} (read : (step s e).trees.get a = some t) :
    (∃ i, s.trees.get i = some t) ∨
      ∃ l r, s.trees.get (leader s.uf e.tail) = some l ∧
        s.trees.get (leader s.uf e.head) = some r ∧ t = .join l e r := by
  rcases step_change s good e with ⟨_,trees,_⟩ | ⟨left,right,_,_,trees,_⟩
  · exact .inl ⟨a,trees ▸ read⟩
  · rw [trees,put_read,put_read] at read
    split at read
    · exact .inr ⟨_,_,left,right,(Option.some.inj read).symm⟩
    · split at read
      · contradiction
      · exact .inl ⟨a,read⟩

section Ordered

variable [LinearOrder W]

def Tree.Ordered : Tree n I W → Prop
  | .leaf _ => True
  | .join l e r => l.Ordered ∧ r.Ordered ∧ ∀ f ∈ l.links ++ r.links, f.height ≤ e.height

structure History (s : State n I W) (found : List (Link n I W)) : Prop where
  valid : Valid s
  origin : ∀ a t, s.trees.get a = some t → ∀ e ∈ t.links, e ∈ found
  ordered : ∀ a t, s.trees.get a = some t → t.Ordered
  exact : ∀ (allow : W → Prop), (∀ {u v}, u ≤ v → allow v → allow u) →
    ∀ x y, Class s allow x y ↔ Path (Arc found allow) x y

theorem query_history {s : State n I W} {past : List (Link n I W)} (history : History s past) (x : Fin n) :
    History (query s x).1 past :=
  ⟨query_valid s history.valid x,history.origin,history.ordered,history.exact⟩

theorem initial_history (n : Nat) : History (initial n : State n I W) [] := by
  have read (x : Fin n) : (initial n : State n I W).trees.get x = some (.leaf x) :=
    Vector.getElem_ofFn x.isLt
  have none : ∀ (r : Fin n) (t : Tree n I W), (initial n).trees.get r = some t → ∀ e ∈ t.links, False := by
    intro r t h e mem
    rw [read r] at h
    cases h
    simp [Tree.links] at mem
  refine ⟨initial_valid n,fun r t h e mem => (none r t h e mem).elim,?_,?_⟩
  · intro r t h
    rw [read r] at h
    cases h
    trivial
  · intro allow _ x y
    constructor
    · rintro ⟨r,t,atR,inside⟩
      rw [read r] at atR
      cases atR
      rcases inside with ⟨rfl,rfl⟩
      exact .nil _
    · intro path
      cases path with
      | nil => exact ⟨x,.leaf x,read x,⟨rfl,rfl⟩⟩
      | cons step _ => simp [Arc] at step

theorem extend_history {s : State n I W} {past : List (Link n I W)}
    (history : History s past) (e : Link n I W) (ordered : ∀ f ∈ past, f.height ≤ e.height) :
    History (step s e) (e :: past) := by
  have origin (a : Fin n) (t : Tree n I W) (h : (step s e).trees.get a = some t) :
      ∀ f ∈ t.links, f ∈ e :: past := by
    rcases after_read history.valid e h with ⟨i,old⟩ | ⟨l,r,left,right,rfl⟩
    · intro f mem
      exact List.mem_cons_of_mem _ (history.origin _ _ old f mem)
    · intro f mem
      rcases List.mem_cons.1 mem with rfl | other
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ((List.mem_append.1 other).elim
          (history.origin _ _ left f) (history.origin _ _ right f))
  refine ⟨step_valid s history.valid e,origin,?_,?_⟩
  · intro a t h
    rcases after_read history.valid e h with ⟨i,old⟩ | ⟨l,r,left,right,rfl⟩
    · exact history.ordered _ _ old
    · refine ⟨history.ordered _ _ left,history.ordered _ _ right,?_⟩
      intro f mem
      exact ordered f ((List.mem_append.1 mem).elim
        (history.origin _ _ left f) (history.origin _ _ right f))
  · intro allow down x y
    by_cases admit : allow e.height
    · have smallOld (a t) (h : s.trees.get a = some t) (f) (mem : f ∈ t.links) :
          allow f.height := down (ordered f (history.origin a t h f mem)) admit
      have smallNew (a t) (h : (step s e).trees.get a = some t) (f) (mem : f ∈ t.links) :
          allow f.height := by
        rcases List.mem_cons.1 (origin a t h f mem) with rfl | old
        · exact admit
        · exact down (ordered f old) admit
      rw [full_class _ (step_valid s history.valid e) allow smallNew]
      apply expanded_path admit (fun x y =>
        (full_class s history.valid allow smallOld x y).symm.trans (history.exact allow down x y))
      rcases step_change s history.valid e with ⟨same,_,leaders⟩ |
        ⟨left,right,different,orient,trees,leaders⟩
      · exact .inl ⟨same,funext leaders⟩
      · exact .inr ⟨_,_,different,orient,funext leaders⟩
    · have sameClass : Class (step s e) allow x y ↔ Class s allow x y := by
        rcases step_change s history.valid e with ⟨_,trees,_⟩ |
          ⟨left,right,different,orient,trees,_⟩
        · simp [Class,trees]
        · exact closed_fuse admit left right different orient trees x y
      rw [sameClass,history.exact allow down]
      exact ⟨Path.mono arc_old,Path.mono (fun h => (arc_split h).elim id (fun a => (admit a.1).elim))⟩

private theorem fold_history {s : State n I W} {past : List (Link n I W)}
    (history : History s past) (es : List (Link n I W))
    (order : es.Pairwise (fun a b => a.height ≤ b.height))
    (lower : ∀ f ∈ past, ∀ e ∈ es, f.height ≤ e.height) :
    History (es.foldl step s) (es.reverse ++ past) := by
  induction es generalizing s past with
  | nil => exact history
  | cons e rest ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.1 order
    have next := extend_history history e (fun f mem => lower f mem e List.mem_cons_self)
    rw [List.reverse_cons,List.append_assoc]
    apply ih next sorted
    intro f mem a pending
    rcases List.mem_cons.1 mem with rfl | older
    · exact first a pending
    · exact lower f older a (List.mem_cons_of_mem _ pending)

theorem build_history (es : List (Link n I W)) (sorted : es.Pairwise (fun a b => a.height ≤ b.height)) :
    History (build es) es.reverse := by
  simpa only [build,List.append_nil] using fold_history (initial_history n) es sorted (by simp)

/-- Actual forest classes exactly realize the supplied undirected link graph
at every downward-closed cut, including all equal-priority merges. -/
theorem build_exact (es : List (Link n I W)) (sorted : es.Pairwise (fun a b => a.height ≤ b.height))
    (allow : W → Prop) (down : ∀ {u v}, u ≤ v → allow v → allow u) (x y : Fin n) :
    Class (build es) allow x y ↔ Path (Arc es allow) x y := by
  rw [(build_history es sorted).exact allow down]
  have readable {x y : Fin n} : Arc es.reverse allow x y ↔ Arc es allow x y := by
    simp [Arc]
  exact ⟨Path.mono (fun h => readable.1 h),Path.mono (fun h => readable.2 h)⟩

theorem strict_exact (es : List (Link n I W)) (sorted : es.Pairwise (fun a b => a.height ≤ b.height))
    (a : W) (x y : Fin n) :
    Class (build es) (· < a) x y ↔ Path (Arc es (· < a)) x y :=
  build_exact es sorted _ (fun p h => p.trans_lt h) x y

theorem inclusive_exact (es : List (Link n I W)) (sorted : es.Pairwise (fun a b => a.height ≤ b.height))
    (a : W) (x y : Fin n) :
    Class (build es) (· ≤ a) x y ↔ Path (Arc es (· ≤ a)) x y :=
  build_exact es sorted _ (fun p h => p.trans h) x y

theorem forest_ordered (es : List (Link n I W)) (sorted : es.Pairwise (fun a b => a.height ≤ b.height))
    {t : Tree n I W} (inForest : t ∈ forest (build es)) : t.Ordered := by
  obtain ⟨r, read⟩ := (mem_forest _ _).1 inForest
  exact (build_history es sorted).ordered _ _ read

theorem forest_link {es : List (Link n I W)} (sorted : es.Pairwise (fun a b => a.height ≤ b.height))
    {t : Tree n I W} (inForest : t ∈ forest (build es)) {e : Link n I W}
    (inTree : e ∈ t.links) : e ∈ es := by
  obtain ⟨r,read⟩ := (mem_forest _ _).1 inForest
  exact List.mem_reverse.1 ((build_history es sorted).origin _ _ read _ inTree)

end Ordered

/-- Compact the surviving roots of a cut. An accepted parent emits one
whole subtree; a rejected parent contributes its recursively cut children. -/
def Tree.cutSubtrees (accept : W → Bool) : Tree n I W → List (Tree n I W)
  | .leaf x => [.leaf x]
  | .join l e r => if accept e.height then [.join l e r] else l.cutSubtrees accept ++ r.cutSubtrees accept

theorem Tree.cutSubtrees_exact (accept : W → Bool) (t : Tree n I W) (x y : Fin n) :
    (∃ node ∈ t.cutSubtrees accept, x ∈ node.leaves ∧ y ∈ node.leaves) ↔
      t.Cut (fun w => accept w = true) x y := by
  induction t with
  | leaf v => simp [Tree.cutSubtrees,Tree.Cut,Tree.leaves]
  | join l e r il ir =>
    cases ht : accept e.height with
    | false =>
      simp only [Tree.cutSubtrees,ht,Bool.false_eq_true,ite_false,Tree.Cut,false_and,or_false]
      constructor
      · rintro ⟨node,mem,xin,yin⟩
        exact (List.mem_append.1 mem).elim
          (fun h => .inl (il.1 ⟨node,h,xin,yin⟩)) (fun h => .inr (ir.1 ⟨node,h,xin,yin⟩))
      · rintro (left | right)
        · obtain ⟨node,h,xin,yin⟩ := il.2 left
          exact ⟨node,List.mem_append_left _ h,xin,yin⟩
        · obtain ⟨node,h,xin,yin⟩ := ir.2 right
          exact ⟨node,List.mem_append_right _ h,xin,yin⟩
    | true =>
      constructor
      · rintro ⟨node,mem,xin,yin⟩
        have identity : node = .join l e r := by simpa [Tree.cutSubtrees,ht] using mem
        subst node
        exact .inr (.inr ⟨ht,xin,yin⟩)
      · intro c
        obtain ⟨xin,yin⟩ := Tree.cut_inside _ _ c
        exact ⟨.join l e r,by simp [Tree.cutSubtrees,ht],xin,yin⟩

def cutForest (state : State n I W) (accept : W → Bool) : List (Tree n I W) :=
  (forest state).flatMap (Tree.cutSubtrees accept)

theorem cutForest_exact [LinearOrder W] (es : List (Link n I W))
    (sorted : es.Pairwise (fun a b => a.height ≤ b.height)) (accept : W → Bool)
    (down : ∀ {u v}, u ≤ v → accept v = true → accept u = true) (x y : Fin n) :
    (∃ t ∈ cutForest (build es) accept, x ∈ t.leaves ∧ y ∈ t.leaves) ↔
      Path (Arc es (fun w => accept w = true)) x y := by
  rw [← build_exact es sorted _ down, class_in_forest]
  constructor
  · rintro ⟨t,mem,xin,yin⟩
    obtain ⟨node,nin,seen⟩ := List.mem_flatMap.1 mem
    exact ⟨node,nin,(node.cutSubtrees_exact accept x y).1 ⟨t,seen,xin,yin⟩⟩
  · rintro ⟨node,nin,c⟩
    obtain ⟨t,mem,xin,yin⟩ := (node.cutSubtrees_exact accept x y).2 c
    exact ⟨t,List.mem_flatMap.2 ⟨node,nin,mem⟩,xin,yin⟩

/-- Erase certified link IDs only at the interface that reads node heights.
The tree that owns the original edge IDs remains available. -/
def Tree.real {n : Nat} {I : Type*} (mark : Fin n → Bool) : Tree n I ℝ≥0 → MarkTree.Tree ℝ
  | .leaf x => .vertex (mark x)
  | .join l e r => .join (l.real mark) (e.height : ℝ) (r.real mark)

private theorem Tree.unit_le {n : Nat} {I : Type*} (mark : Fin n → Bool)
    (t : Tree n I ℝ≥0) (b : ℝ≥0) (low : ∀ e ∈ t.links, e.height ≤ b) :
    BarrierOrder.unit (t.real mark) ≤ (b : ℝ) := by
  cases t with
  | leaf x => exact b.coe_nonneg
  | join l e r => exact_mod_cast (low e List.mem_cons_self)

theorem Tree.real_ordered {n : Nat} {I : Type*} (mark : Fin n → Bool)
    (t : Tree n I ℝ≥0) (ordered : t.Ordered) : BarrierOrder.HeightOrdered (t.real mark) := by
  induction t with
  | leaf x => trivial
  | join l e r il ir =>
    obtain ⟨a,b,fees⟩ := ordered
    exact ⟨l.unit_le mark e.height (fun f m => fees f (List.mem_append_left _ m)),
      r.unit_le mark e.height (fun f m => fees f (List.mem_append_right _ m)),il a,ir b⟩

section Siblings

open NativeSCCDFS (Rows Edge)

def Acyclic (rows : Rows n) : Prop := ∀ x y, Edge rows x y → ¬ Path (Edge rows) y x

private theorem acyclic_mutual {rows : Rows n} (acyclic : Acyclic rows) {x y : Fin n}
    (there : Path (Edge rows) x y) (back : Path (Edge rows) y x) : x = y := by
  cases there with
  | nil => rfl
  | cons edge tail => exact (acyclic _ _ edge (tail.append back)).elim

private def singletonClasses (q : NativeSCC.Components n) {rows : Rows n}
    (ok : q.Valid rows) (acyclic : Acyclic rows) : Fin n ≃ Fin q.c where
  toFun := q.owner.get
  invFun := q.roots.get
  left_inv := fun x =>
    acyclic_mutual acyclic (ok.back x) (ok.there x)
  right_inv := ok.root

private def rankFlip (c : Nat) : Fin c ≃ Fin c :=
  ⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩

private def sameSize {c n : Nat} (h : c = n) : Fin c ≃ Fin n :=
  ⟨fun x => ⟨x.val,h ▸ x.isLt⟩,fun x => ⟨x.val,h.symm ▸ x.isLt⟩,
    fun _ => Fin.ext rfl,fun _ => Fin.ext rfl⟩

/-- Order sibling classes or roots by the actual acyclic cheap arc rows.
SCC numbering runs in linear passes; acyclicity makes each SCC a singleton. -/
def siblingRank (rows reverse : Rows n) (mirror : ∀ x y, Edge rows x y ↔ Edge reverse y x)
    (acyclic : Acyclic rows) : Fin n ≃ Fin n :=
  let result := NativeSCC.components rows reverse mirror
  let enumeration := singletonClasses result (NativeSCC.components_valid mirror) acyclic
  let card : result.c = n := by simpa using (Fintype.card_congr enumeration).symm
  enumeration.trans ((rankFlip result.c).trans (sameSize card))

theorem siblingRank_forward {rows reverse : Rows n} (mirror : ∀ x y, Edge rows x y ↔ Edge reverse y x)
    (acyclic : Acyclic rows) {x y : Fin n} (edge : Edge rows x y) :
    siblingRank rows reverse mirror acyclic x < siblingRank rows reverse mirror acyclic y := by
  let q := NativeSCC.components rows reverse mirror
  have good : q.Valid rows := NativeSCC.components_valid mirror
  have distinct : q.owner.get x ≠ q.owner.get y := by
    intro eq
    exact acyclic x y edge ((good.same_iff_mutual x y).1 eq).2
  have h := good.sinkFirst edge distinct
  change (q.owner.get x).rev < (q.owner.get y).rev
  exact Fin.rev_lt_rev.2 h

def siblingSites (rows reverse : Rows n) (mirror : ∀ x y, Edge rows x y ↔ Edge reverse y x)
    (acyclic : Acyclic rows) : Vector (Fin n) n :=
  let rank := siblingRank rows reverse mirror acyclic
  Vector.ofFn rank.symm

theorem siblingSites_rank (rows reverse : Rows n) (mirror : ∀ x y, Edge rows x y ↔ Edge reverse y x)
    (acyclic : Acyclic rows) (i : Fin n) :
    siblingRank rows reverse mirror acyclic ((siblingSites rows reverse mirror acyclic).get i) = i := by
  have read : (siblingSites rows reverse mirror acyclic).get i =
      (siblingRank rows reverse mirror acyclic).symm i := Vector.getElem_ofFn i.isLt
  rw [read,Equiv.apply_symm_apply]

theorem siblingSites_forward {rows reverse : Rows n} (mirror : ∀ x y, Edge rows x y ↔ Edge reverse y x)
    (acyclic : Acyclic rows) {i j : Fin n}
    (edge : Edge rows ((siblingSites rows reverse mirror acyclic).get i)
      ((siblingSites rows reverse mirror acyclic).get j)) : i < j := by
  simpa only [siblingSites_rank] using siblingRank_forward mirror acyclic edge

end Siblings

end UndirectedSSSP.NativeMergeHierarchy
