import Std

/-!
# Median-split grouping of a finite ordered undirected graph

Vertex names are their semantic positions in a finite strict order. An arbitrary seed
permutation and the order of every adjacency row are independent of these positions.
The executable specification stores finite lists. The array implementation of the
same incidence schedule is supplied alongside it.
-/
namespace SSSP.OrderedGrouping

structure Block where
  lo : Nat
  hi : Nat
  sites : List Nat
  deriving DecidableEq, Repr, Inhabited

def Block.Inside (b : Block) (x : Nat) : Prop := b.lo ≤ x ∧ x < b.hi
instance (b : Block) (x : Nat) : Decidable (b.Inside x) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure Leaf (d k lo hi : Nat) where
  sites : List Nat
  lower : k ≤ sites.length
  upper : sites.length < 2*d
  nodup : sites.Nodup
  bounds : ∀ x ∈ sites, lo ≤ x ∧ x < hi

inductive Tree (d : Nat) : Nat → Nat → Nat → Type where
  | atom {k lo hi} (v : Leaf d k lo hi) : Tree d k lo hi
  | fork {k lo hi} (p : Nat) (lp : lo < p) (ph : p < hi)
      (left : Tree d d lo p) (right : Tree d d p hi) : Tree d k lo hi

namespace Tree

def sites : {k lo hi : Nat} → Tree d k lo hi → List Nat
  | _, _, _, .atom v => v.sites
  | _, _, _, .fork _ _ _ l r => l.sites ++ r.sites

def pivots : {k lo hi : Nat} → Tree d k lo hi → List Nat
  | _, _, _, .atom _ => []
  | _, _, _, .fork p _ _ l r => p :: (l.pivots ++ r.pivots)

def leaves : {k lo hi : Nat} → Tree d k lo hi → List Block
  | _, lo, hi, .atom v => [⟨lo, hi, v.sites⟩]
  | _, _, _, .fork _ _ _ l r => l.leaves ++ r.leaves

def cell (z : Nat) : {k lo hi : Nat} → Tree d k lo hi → Block
  | _, lo, hi, .atom v => ⟨lo, hi, v.sites⟩
  | _, _, _, .fork p _ _ l r => if z < p then l.cell z else r.cell z

theorem flatten_leaves (t : Tree d k lo hi) : t.leaves.flatMap Block.sites = t.sites := by
  induction t with
  | atom _ => simp [leaves, sites]
  | fork _ _ _ _ _ il ir => simp [leaves, sites, il, ir]

theorem leaf_info (t : Tree d k lo hi) (b : Block) (hb : b ∈ t.leaves) :
    lo ≤ b.lo ∧ b.hi ≤ hi ∧ b.sites.length < 2*d ∧
    (∀ x ∈ b.sites, b.Inside x) ∧
    (b.lo = lo ∨ b.lo ∈ t.pivots) ∧ (b.hi = hi ∨ b.hi ∈ t.pivots) := by
  induction t with
  | atom v =>
    simp [leaves] at hb
    subst b
    exact ⟨Nat.le_refl _, Nat.le_refl _, v.upper, v.bounds, Or.inl rfl, Or.inl rfl⟩
  | fork p lp ph l r il ir =>
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨a,h,c,e,f,g⟩ := il hb
      refine ⟨a, Nat.le_trans h (Nat.le_of_lt ph), c, e, ?_, ?_⟩
      · rcases f with f | f
        · exact .inl f
        · exact .inr (by simp [pivots, f])
      · rcases g with g | g
        · exact .inr (by simp [pivots, g])
        · exact .inr (by simp [pivots, g])
    · obtain ⟨a,h,c,e,f,g⟩ := ir hb
      refine ⟨Nat.le_trans (Nat.le_of_lt lp) a, h, c, e, ?_, ?_⟩
      · rcases f with f | f
        · exact .inr (by simp [pivots, f])
        · exact .inr (by simp [pivots, f])
      · rcases g with g | g
        · exact .inl g
        · exact .inr (by simp [pivots, g])

theorem cell_of_inside (t : Tree d k lo hi) (b : Block) (hb : b ∈ t.leaves)
    (hz : b.Inside z) : t.cell z = b := by
  induction t with
  | atom v =>
    simp [leaves] at hb
    exact hb.symm
  | fork p lp ph l r il ir =>
    rcases List.mem_append.mp hb with hb | hb
    · have h := (leaf_info l b hb).2.1
      have less : z < p := Nat.lt_of_lt_of_le hz.2 h
      simpa [cell, less] using il hb
    · have h := (leaf_info r b hb).1
      have nless : ¬z < p := Nat.not_lt_of_ge (Nat.le_trans h hz.1)
      simpa [cell, nless] using ir hb

theorem cell_of_site (t : Tree d k lo hi) {b : Block} (hb : b ∈ t.leaves)
    (hx : x ∈ b.sites) : t.cell x = b :=
  t.cell_of_inside b hb ((t.leaf_info b hb).2.2.2.1 x hx)

theorem pivot_bounds (t : Tree d k lo hi) (hp : p ∈ t.pivots) : lo < p ∧ p < hi := by
  induction t with
  | atom _ => simp [pivots] at hp
  | fork q lq qh l r il ir =>
    simp [pivots] at hp
    rcases hp with e | h | h
    · subst p; exact ⟨lq, qh⟩
    · obtain ⟨a,b⟩ := il h; exact ⟨a, Nat.lt_trans b qh⟩
    · obtain ⟨a,b⟩ := ir h; exact ⟨Nat.lt_trans lq a, b⟩

theorem dense (t : Tree d k lo hi) (hk : k = d) :
    d * (t.pivots.length + 1) ≤ t.sites.length := by
  induction t with
  | atom v => simpa [pivots, sites, hk] using v.lower
  | fork p lp ph l r il ir =>
    have a := il rfl
    have b := ir rfl
    simp [pivots, sites, Nat.mul_add] at *
    omega

theorem charge (t : Tree d k lo hi) :
    t.pivots.length = 0 ∨ d * (t.pivots.length + 1) ≤ t.sites.length := by
  cases t with
  | atom _ => exact .inl rfl
  | fork p lp ph l r =>
    right
    have a := l.dense rfl
    have b := r.dense rfl
    simp [pivots, sites, Nat.mul_add] at *
    omega

theorem nonempty_sites (hd : 0 < d) (hk : 0 < k) (t : Tree d k lo hi) :
    0 < t.sites.length := by
  cases t with
  | atom v => exact Nat.lt_of_lt_of_le hk v.lower
  | fork p lp ph l r =>
    have a := l.dense rfl
    have b : 0 < d * (l.pivots.length + 1) := Nat.mul_pos hd (by omega)
    simp [sites]; omega

end Tree
end SSSP.OrderedGrouping

namespace SSSP.OrderedGrouping

def natLE (a b : Nat) : Bool := decide (a ≤ b)

private theorem strict_sort (xs : List Nat) (nd : xs.Nodup) :
    (xs.mergeSort natLE).Pairwise (· < ·) := by
  have h := List.pairwise_mergeSort (le := natLE)
    (fun a b c ab bc => by simp [natLE] at *; omega)
    (fun a b => by simp [natLE]; omega) xs
  have nondec : (xs.mergeSort natLE).Pairwise (· ≤ ·) := by simpa [natLE] using h
  have distinct := (List.mergeSort_perm xs natLE).nodup_iff.mpr nd
  exact (List.pairwise_and_iff.mpr ⟨nondec, distinct⟩).imp (fun h => by omega)

private theorem head_lower {xs : List Nat} (hne : xs ≠ []) (hs : xs.Pairwise (· < ·))
    (hz : z ∈ xs) : xs.head hne ≤ z := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    rcases List.mem_cons.mp hz with e | h
    · subst z; exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 z h)

structure Halves (d lo hi : Nat) (xs : List Nat) where
  pivot : Nat
  lower : lo < pivot
  upper : pivot < hi
  left : Leaf d d lo pivot
  right : Leaf d d pivot hi
  partition : (left.sites ++ right.sites).Perm xs
  resident : pivot ∈ xs

def halves (hd : 0 < d) (xs : List Nat) (size : xs.length = 2*d)
    (nd : xs.Nodup) (bounds : ∀ x ∈ xs, lo ≤ x ∧ x < hi) : Halves d lo hi xs := by
  let s := xs.mergeSort natLE
  let l := s.take d
  let r := s.drop d
  have sl : s.length = 2*d := by simpa [s] using size
  have ll : l.length = d := by simp [l, sl]; omega
  have rl : r.length = d := by simp [r, sl]; omega
  have ln : l ≠ [] := List.length_pos_iff.mp (by omega)
  have rn : r ≠ [] := List.length_pos_iff.mp (by omega)
  let p := r.head rn
  have pr : p ∈ r := List.head_mem rn
  have ss : s.Pairwise (· < ·) := strict_sort xs nd
  have sn : s.Nodup := (List.mergeSort_perm xs natLE).nodup_iff.mpr nd
  have sb : ∀ x ∈ s, lo ≤ x ∧ x < hi := by
    intro x hx
    exact bounds x (by simpa [s] using hx)
  have lp : ∀ x ∈ l, x < p := fun _ hx => ss.rel_of_mem_take_of_mem_drop hx pr
  have rp : ∀ x ∈ r, p ≤ x := fun _ hx => head_lower rn (ss.sublist (List.drop_sublist d s)) hx
  have bl : ∀ x ∈ l, lo ≤ x ∧ x < p := fun x hx => ⟨(sb x (List.mem_of_mem_take hx)).1, lp x hx⟩
  have br : ∀ x ∈ r, p ≤ x ∧ x < hi := fun x hx => ⟨rp x hx, (sb x (List.mem_of_mem_drop hx)).2⟩
  have leftHead := bl (l.head ln) (List.head_mem ln)
  exact { pivot := p, lower := by omega, upper := (br p pr).2,
          left := ⟨l, by omega, by omega, sn.sublist (List.take_sublist d s), bl⟩,
          right := ⟨r, by omega, by omega, sn.sublist (List.drop_sublist d s), br⟩,
          partition := by simpa [l, r, s] using List.mergeSort_perm xs natLE,
          resident := by simpa [s] using (List.mem_of_mem_drop pr : p ∈ s) }

namespace Tree

structure Addition (t : Tree d k lo hi) (y : Nat) where
  next : Tree d k lo hi
  cover : next.sites.Perm (y :: t.sites)
  shrink : ∀ z, (t.cell z).lo ≤ (next.cell z).lo ∧ (next.cell z).hi ≤ (t.cell z).hi
  origins : ∀ p ∈ next.pivots, p ∈ t.pivots ∨ p ∈ next.sites

/-- Admit a new resident into its unique interval, buying a true median exactly
when that interval reaches capacity. All proof fields are erased by evaluation. -/
def admit (hd : 0 < d) (t : Tree d k lo hi) (y : Nat) (hy : lo ≤ y ∧ y < hi)
    (new : y ∉ t.sites) : Addition t y := by
  cases t with
  | atom v =>
    let xs := y :: v.sites
    have nd : xs.Nodup := List.nodup_cons.mpr ⟨new, v.nodup⟩
    have vb : ∀ x ∈ xs, lo ≤ x ∧ x < hi := by
      intro x hx
      rcases List.mem_cons.mp hx with e | h
      · simpa [e] using hy
      · exact v.bounds x h
    have len : xs.length = v.sites.length + 1 := rfl
    if full : xs.length = 2*d then
      let a := halves hd xs full nd vb
      let u : Tree d k lo hi := .fork a.pivot a.lower a.upper (.atom a.left) (.atom a.right)
      refine ⟨u, a.partition, ?_, ?_⟩
      · intro z
        by_cases zh : z < a.pivot <;> simp [u, cell, zh, Nat.le_of_lt a.lower, Nat.le_of_lt a.upper]
      · intro q hq
        have e : q = a.pivot := by simpa [u, pivots] using hq
        subst q; exact .inr (a.partition.mem_iff.mpr a.resident)
    else
      let w : Leaf d k lo hi := ⟨xs, Nat.le_trans v.lower (by omega), by have := v.upper; omega, nd, vb⟩
      exact ⟨.atom w, List.Perm.refl _, fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩, by simp [pivots]⟩
  | fork p lp ph l r =>
    if yl : y < p then
      let a := admit hd l y ⟨hy.1, yl⟩ (fun h => new (List.mem_append_left _ h))
      refine ⟨.fork p lp ph a.next r, ?_, ?_, ?_⟩
      · exact a.cover.append_right r.sites
      · intro z; by_cases zl : z < p
        · simpa [cell, zl] using a.shrink z
        · simp [cell, zl]
      · intro q hq
        simp [pivots] at hq
        rcases hq with eq | h | h
        · exact .inl (by simp [pivots,eq])
        · rcases a.origins q h with old | live
          · exact .inl (by simp [pivots,old])
          · exact .inr (List.mem_append_left _ live)
        · exact .inl (by simp [pivots,h])
    else
      let a := admit hd r y ⟨by omega, hy.2⟩ (fun h => new (List.mem_append_right _ h))
      refine ⟨.fork p lp ph l a.next, ?_, ?_, ?_⟩
      · exact (a.cover.append_left l.sites).trans List.perm_middle
      · intro z; by_cases zl : z < p
        · simp [cell, zl]
        · simpa [cell, zl] using a.shrink z
      · intro q hq
        simp [pivots] at hq
        rcases hq with eq | h | h
        · exact .inl (by simp [pivots,eq])
        · exact .inl (by simp [pivots,h])
        · rcases a.origins q h with old | live
          · exact .inl (by simp [pivots,old])
          · exact .inr (List.mem_append_right _ live)
termination_by sizeOf t

end Tree
end SSSP.OrderedGrouping

namespace SSSP.OrderedGrouping

abbrev Rows := Nat → List Nat
abbrev Incidence := Nat × Nat

def row (adj : Rows) (x : Nat) : List Incidence := (adj x).map (fun y => (x,y))

def degreeSum (adj : Rows) : List Nat → Nat
  | [] => 0
  | x :: xs => (adj x).length + degreeSum adj xs

private theorem degreeSum_perm (adj : Rows) (h : xs.Perm ys) :
    degreeSum adj xs = degreeSum adj ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [degreeSum, ih]
  | swap _ _ _ => simp [degreeSum, Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

def Pending (adj : Rows) (t : Tree d 1 0 n) (rest : List Nat) (q : List Incidence) :=
  ∀ x ∈ t.sites, ∀ y ∈ rest, y ∈ adj x → (t.cell x).Inside y → (x,y) ∈ q

structure Phase (d n : Nat) (adj : Rows) (pool : List Nat) (work : Nat) where
  tree : Tree d 1 0 n
  rest : List Nat
  perm : (tree.sites ++ rest).Perm pool
  closed : ∀ b ∈ tree.leaves, ∀ x ∈ b.sites, ∀ y ∈ rest, y ∈ adj x → ¬b.Inside y
  resident : ∀ p ∈ tree.pivots, p ∈ tree.sites
  reads : Nat
  account : reads + degreeSum adj rest = work

def Phase.bump (v : Phase d n adj pool w) (e : w+1 = work) :
    Phase d n adj pool work :=
  ⟨v.tree, v.rest, v.perm, v.closed, v.resident, v.reads + 1, by have := v.account; omega⟩

def drain (hd : 0 < d) (adj : Rows) (pool : List Nat) (nd : pool.Nodup)
    (ub : ∀ x ∈ pool, x < n) (t : Tree d 1 0 n) (rest : List Nat) (q : List Incidence)
    (perm : (t.sites ++ rest).Perm pool) (pending : Pending adj t rest q)
    (resident : ∀ p ∈ t.pivots, p ∈ t.sites) :
    Phase d n adj pool (q.length + degreeSum adj rest) := by
  cases q with
  | nil =>
    refine ⟨t, rest, perm, ?_, resident, 0, by simp⟩
    intro b hb x hx y hy edge inside
    have xs : x ∈ t.sites := by
      rw [← t.flatten_leaves]; exact List.mem_flatMap.mpr ⟨b, hb, hx⟩
    have he := pending x xs y hy edge (by simpa [t.cell_of_site hb hx] using inside)
    exact List.not_mem_nil he
  | cons e q =>
    obtain ⟨x,y⟩ := e
    if admit : y ∈ rest ∧ (t.cell x).Inside y then
      have joined := perm.nodup_iff.mpr nd
      have parts := List.pairwise_append.mp joined
      have rnd : rest.Nodup := parts.2.1
      have fresh : y ∉ t.sites := fun h => (parts.2.2 y h y admit.1) rfl
      have yBound := ub y (perm.mem_iff.mp (List.mem_append_right t.sites admit.1))
      let add := t.admit hd y ⟨Nat.zero_le _, yBound⟩ fresh
      let newRest := rest.erase y
      let newQ := q ++ row adj y
      have newPerm : (add.next.sites ++ newRest).Perm pool := by
        apply (add.cover.append_right newRest).trans
        apply List.perm_middle.symm.trans
        exact ((List.perm_cons_erase admit.1).symm.append_left t.sites).trans perm
      have newPending : Pending adj add.next newRest newQ := by
        intro a ha b hb edge inside
        have hb' : b ≠ y ∧ b ∈ rest := rnd.mem_erase_iff.mp hb
        rcases List.mem_cons.mp (add.cover.mem_iff.mp ha) with ay | old
        · subst a
          apply List.mem_append_right q
          exact List.mem_map.mpr ⟨b, edge, rfl⟩
        · have shr := add.shrink a
          have oldIn : (t.cell a).Inside b :=
            ⟨Nat.le_trans shr.1 inside.1, Nat.lt_of_lt_of_le inside.2 shr.2⟩
          have mem := pending a old b hb'.2 edge oldIn
          apply List.mem_append_left _
          rcases List.mem_cons.mp mem with head | tail
          · exact False.elim (hb'.1 (congrArg Prod.snd head))
          · exact tail
      have mass := degreeSum_perm adj (List.perm_cons_erase admit.1)
      change degreeSum adj rest = (adj y).length + degreeSum adj newRest at mass
      have account : (newQ.length + degreeSum adj newRest) + 1 =
          ((x,y)::q).length + degreeSum adj rest := by
        simp [newQ, row, mass, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      have dec : newQ.length + degreeSum adj newRest <
          ((x,y)::q).length + degreeSum adj rest := by omega
      have origins : ∀ p ∈ add.next.pivots, p ∈ add.next.sites := by
        intro p hp
        rcases add.origins p hp with old | live
        · exact add.cover.mem_iff.mpr (List.mem_cons_of_mem y (resident p old))
        · exact live
      exact (drain hd adj pool nd ub add.next newRest newQ newPerm newPending origins).bump account
    else
      have nextPending : Pending adj t rest q := by
        intro a ha b hb edge inside
        rcases List.mem_cons.mp (pending a ha b hb edge inside) with head | tail
        · have ax : a = x := congrArg Prod.fst head
          have bY : b = y := congrArg Prod.snd head
          subst a; subst b
          exact False.elim (admit ⟨hb,inside⟩)
        · exact tail
      have account : (q.length + degreeSum adj rest) + 1 =
          ((x,y)::q).length + degreeSum adj rest := by simp; omega
      have dec : q.length + degreeSum adj rest <
          ((x,y)::q).length + degreeSum adj rest := by omega
      exact (drain hd adj pool nd ub t rest q perm nextPending resident).bump account
termination_by q.length + degreeSum adj rest
decreasing_by all_goals subst_vars; exact dec

def initialPhase (hd : 0 < d) (adj : Rows) (seed : Nat) (xs : List Nat)
    (nd : (seed::xs).Nodup) (ub : ∀ x ∈ seed::xs, x < n) :
    Phase d n adj (seed::xs) (degreeSum adj (seed::xs)) := by
  let v : Leaf d 1 0 n := ⟨[seed], by simp, by simp; omega, by simp, by
    intro z hz; simp at hz; subst z; exact ⟨Nat.zero_le _, ub seed (by simp)⟩⟩
  let t : Tree d 1 0 n := .atom v
  have pend : Pending adj t xs (row adj seed) := by
    intro x hx y _ edge _
    have xe : x = seed := by simpa [t, v, Tree.sites] using hx
    subst x; exact List.mem_map.mpr ⟨y,edge,rfl⟩
  let result := drain hd adj (seed::xs) nd ub t xs (row adj seed)
    (List.Perm.refl _) pend (by simp [t,Tree.pivots])
  exact ⟨result.tree,result.rest,result.perm,result.closed,result.resident,result.reads,
    by simpa [row,degreeSum] using result.account⟩

end SSSP.OrderedGrouping

namespace SSSP.OrderedGrouping

abbrev SymmetricRows (adj : Rows) := ∀ {x y}, y ∈ adj x → x ∈ adj y

structure BlockOK (d n : Nat) (pivots : List Nat) (b : Block) : Prop where
  size : b.sites.length < 2*d
  inside : ∀ x ∈ b.sites, b.Inside x
  lower : b.lo = 0 ∨ b.lo ∈ pivots
  upper : b.hi = n ∨ b.hi ∈ pivots

private theorem BlockOK.enlarge (w : BlockOK d n ps b) (f : ∀ x ∈ ps, x ∈ qs) :
    BlockOK d n qs b :=
  ⟨w.size, w.inside, w.lower.imp_right (f _), w.upper.imp_right (f _)⟩

private theorem Tree.pivots_nodup (t : Tree d k lo hi) : t.pivots.Nodup := by
  induction t with
  | atom _ => simp [pivots]
  | fork p lp ph l r il ir =>
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · have e := (l.pivot_bounds h).2; omega
      · have e := (r.pivot_bounds h).1; omega
    · apply List.pairwise_append.mpr
      refine ⟨il, ir, ?_⟩
      intro x hx y hy
      have a := (l.pivot_bounds hx).2
      have b := (r.pivot_bounds hy).1
      omega

private theorem Tree.root_block (t : Tree d 1 0 n) (b : Block) (hb : b ∈ t.leaves) :
    BlockOK d n t.pivots b := by
  obtain ⟨_,_,size,ins,low,high⟩ := t.leaf_info b hb
  exact ⟨size,ins,low,high⟩

/-- Concrete terminal forest and its uniform edge certificate. -/
structure Cover (d n : Nat) (adj : Rows) (vs : List Nat) where
  blocks : List Block
  pivots : List Nat
  reads : Nat
  partition : (blocks.flatMap Block.sites).Perm vs
  valid : ∀ b ∈ blocks, BlockOK d n pivots b
  actual : ∀ p ∈ pivots, p < n
  purchased_vertices : ∀ p ∈ pivots, p ∈ vs
  distinct_purchases : pivots.Nodup
  charge : pivots.length = 0 ∨ d * (pivots.length+1) ≤ vs.length
  scan_count : reads = degreeSum adj vs
  separated : ∀ b ∈ blocks, ∀ c ∈ blocks, ∀ x ∈ b.sites, ∀ y ∈ c.sites,
    x < y → y ∈ adj x → b ≠ c → b.hi ≤ y ∨ x < c.lo

private theorem Cover.member (c : Cover d n adj vs) (hb : b ∈ c.blocks) (hx : x ∈ b.sites) :
    x ∈ vs := c.partition.mem_iff.mp (List.mem_flatMap.mpr ⟨b,hb,hx⟩)

private theorem add_charge {d p q s v : Nat} (a : p=0 ∨ d*(p+1) ≤ s)
    (b : q=0 ∨ d*(q+1) ≤ v) : p+q=0 ∨ d*(p+q+1) ≤ s+v := by
  rcases a with a | a <;> rcases b with b | b
  · exact .inl (by omega)
  · right; simp [a]; omega
  · right; simp [b]; omega
  · right; simp [Nat.mul_add] at *; omega

/-- Complete the FIFO growth over an arbitrary seed list of distinct ordered vertices. -/
def terminalCover (hd : 0 < d) (adj : Rows) (symm : SymmetricRows adj) (vs : List Nat)
    (nd : vs.Nodup) (ub : ∀ x ∈ vs, x < n) : Cover d n adj vs := by
  cases vs with
  | nil =>
    exact { blocks := [], pivots := [], reads := 0, partition := .nil,
            valid := by simp, actual := by simp, purchased_vertices := by simp, distinct_purchases := .nil, charge := .inl rfl,
            scan_count := rfl, separated := by simp }
  | cons seed xs =>
    let phase := initialPhase hd adj seed xs nd ub
    let t := phase.tree
    have perm := phase.perm
    have parts := List.pairwise_append.mp (perm.nodup_iff.mpr nd)
    have ub' : ∀ x ∈ phase.rest, x < n := fun x hx => ub x (perm.mem_iff.mp (List.mem_append_right _ hx))
    have mass := perm.length_eq
    rw [List.length_append] at mass
    change t.sites.length + phase.rest.length = (seed::xs).length at mass
    have pos := t.nonempty_sites hd (by decide)
    have dec : phase.rest.length < (seed::xs).length := by omega
    let next := terminalCover hd adj symm phase.rest parts.2.1 ub'
    refine { blocks := t.leaves ++ next.blocks, pivots := t.pivots ++ next.pivots,
             reads := phase.reads + next.reads, partition := ?_, valid := ?_, actual := ?_,
             purchased_vertices := ?_, distinct_purchases := ?_, charge := ?_, scan_count := ?_, separated := ?_ }
    · simp only [List.flatMap_append, Tree.flatten_leaves]
      exact (next.partition.append_left t.sites).trans perm
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (t.root_block b hb).enlarge (fun _ h => List.mem_append_left _ h)
      · exact (next.valid b hb).enlarge (fun _ h => List.mem_append_right _ h)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (t.pivot_bounds hp).2
      · exact next.actual p hp
    · intro p hp
      apply perm.mem_iff.mp
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (phase.resident p hp)
      · exact List.mem_append_right _ (next.purchased_vertices p hp)
    · apply List.pairwise_append.mpr
      exact ⟨t.pivots_nodup, next.distinct_purchases,
        fun p hp q hq => parts.2.2 p (phase.resident p hp) q (next.purchased_vertices q hq)⟩
    · simpa [mass] using add_charge t.charge next.charge
    · simpa [next.scan_count] using phase.account
    · intro b hb c hc x hx y hy xy edge different
      rcases List.mem_append.mp hb with hb | hb <;> rcases List.mem_append.mp hc with hc | hc
      · have xb := (t.root_block b hb).inside x hx
        by_cases v : b.hi ≤ y
        · exact .inl v
        · have yi : b.Inside y := ⟨Nat.le_trans xb.1 (Nat.le_of_lt xy), by omega⟩
          exact False.elim (different ((t.cell_of_inside b hb yi).symm.trans (t.cell_of_site hc hy)))
      · have xb := (t.root_block b hb).inside x hx
        have stop := phase.closed b hb x hx y (next.member hc hy) edge
        by_cases v : b.hi ≤ y
        · exact .inl v
        · exact False.elim (stop ⟨Nat.le_trans xb.1 (Nat.le_of_lt xy), by omega⟩)
      · have yb := (t.root_block c hc).inside y hy
        have stop := phase.closed c hc y hy x (next.member hb hx) (symm edge)
        by_cases v : x < c.lo
        · exact .inr v
        · exact False.elim (stop ⟨by omega, Nat.lt_trans xy yb.2⟩)
      · exact next.separated b hb c hc x hx y hy xy edge different
termination_by vs.length
decreasing_by all_goals subst_vars; exact dec

end SSSP.OrderedGrouping

namespace SSSP.OrderedGrouping

/-- Least element with a finite sentinel representing the empty minimum. -/
def least (top : Nat) : List Nat → Nat
  | [] => top
  | x::xs => min x (least top xs)

private theorem least_top (n : Nat) (xs : List Nat) : least n xs ≤ n := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

private theorem least_le (n : Nat) (hx : x ∈ xs) : least n xs ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with e | h
    · subst x; exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

private theorem least_source (n : Nat) (xs : List Nat) : least n xs = n ∨ least n xs ∈ xs := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    by_cases h : x ≤ least n xs
    · exact .inr (by simp [least, Nat.min_def, h])
    · rcases ih with e | i
      · exact .inl (by simpa [least, Nat.min_def, h] using e)
      · exact .inr (by simp [least, Nat.min_def, h, i])

private theorem lower_least (xn : x ≤ n) (all : ∀ z ∈ xs, x ≤ z) : x ≤ least n xs := by
  rcases least_source n xs with e | m
  · simpa [e] using xn
  · exact all _ m

def above (n x : Nat) (cuts : List Nat) := least n (cuts.filter (fun p => decide (x ≤ p)))

private theorem above_le (xp : x ≤ p) (hp : p ∈ cuts) : above n x cuts ≤ p :=
  least_le n (List.mem_filter.mpr ⟨hp,decide_eq_true xp⟩)

private theorem above_self (xn : x ≤ n) (cuts : List Nat) : x ≤ above n x cuts :=
  lower_least xn (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

private theorem above_source (n x : Nat) (cuts : List Nat) : above n x cuts = n ∨ above n x cuts ∈ cuts :=
  (least_source n _).imp_right (fun h => (List.mem_filter.mp h).1)

private theorem above_stable (xy : x ≤ y) (yc : y ≤ above n x cuts) :
    above n x cuts = above n y cuts := by
  unfold above
  apply congrArg (least n)
  apply List.filter_congr
  intro p hp
  by_cases xp : x ≤ p
  · have yp := Nat.le_trans yc (above_le xp hp)
    simp [xp, yp]
  · have yp : ¬ y ≤ p := fun h => xp (Nat.le_trans xy h)
    simp [xp, yp]

namespace Cover

/-- The owner table of the imperative implementation is represented by a finite lookup. -/
def home (c : Cover d n adj vs) (x : Nat) : Block :=
  (c.blocks.find? (fun b => decide (x ∈ b.sites))).getD default

private theorem home_spec (c : Cover d n adj vs) (hx : x ∈ vs) :
    c.home x ∈ c.blocks ∧ x ∈ (c.home x).sites := by
  obtain ⟨b,hb,xb⟩ := List.mem_flatMap.mp (c.partition.mem_iff.mpr hx)
  cases h : c.blocks.find? (fun b => decide (x ∈ b.sites)) with
  | none => exact False.elim ((List.find?_eq_none.mp h b hb) (decide_eq_true xb))
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have xa : x ∈ a.sites := of_decide_eq_true (List.find?_some (p := fun (b : Block) => decide (x ∈ b.sites)) h)
    simpa [home, h] using And.intro ha xa

/-- The list of higher neighbors outside the final block. -/
def exterior (c : Cover d n adj vs) (x : Nat) : List Nat :=
  (adj x).filter (fun y => decide (x<y ∧ y∈vs ∧ c.home x ≠ c.home y))

def first (c : Cover d n adj vs) (x : Nat) := least n (c.exterior x)

def price (c : Cover d n adj vs) (x : Nat) :=
  let y := c.first x
  if (c.home x).hi ≤ y then (c.home x).hi else (c.home y).lo

def proposal (c : Cover d n adj vs) (x : Nat) : Option Nat :=
  if c.first x < n then some (c.price x) else none

private theorem price_spec (c : Cover d n adj vs) (hx : x ∈ vs) (hf : c.first x < n) :
    x < c.price x ∧ c.price x ≤ c.first x ∧ c.price x ∈ c.pivots := by
  let y := c.first x
  have ys : y ∈ c.exterior x := by
    rcases least_source n (c.exterior x) with e | m
    · change c.first x = n at e; omega
    · exact m
  obtain ⟨edge,pred⟩ := List.mem_filter.mp ys
  obtain ⟨xy,hy,diff⟩ := of_decide_eq_true pred
  obtain ⟨b,bx⟩ := c.home_spec hx
  obtain ⟨k,ky⟩ := c.home_spec hy
  have bi := c.valid _ b
  have ki := c.valid _ k
  have sep := c.separated _ b _ k x bx y ky xy edge diff
  have xb := bi.inside _ bx
  have yk := ki.inside _ ky
  by_cases stop : (c.home x).hi ≤ y
  · have p : (c.home x).hi ∈ c.pivots := by
      rcases bi.upper with e | mem
      · have yn : y < n := hf; omega
      · exact mem
    simpa [price, ← show c.first x = y from rfl, stop, y] using And.intro xb.2 (And.intro stop p)
  · have xl : x < (c.home y).lo := sep.resolve_left stop
    have p : (c.home y).lo ∈ c.pivots := by
      rcases ki.lower with e | mem
      · omega
      · exact mem
    change x < (if (c.home x).hi ≤ y then (c.home x).hi else (c.home y).lo) ∧ _
    simp only [price, show c.first x = y from rfl, if_neg stop]
    exact ⟨xl, yk.1, p⟩

def cuts (c : Cover d n adj vs) (b : Block) : List Nat := b.sites.filterMap c.proposal

/-- The first local cut at least the vertex. The sentinel `n` denotes its unbounded tail. -/
def tag (c : Cover d n adj vs) (x : Nat) : Block × Nat :=
  let b := c.home x
  (b, above n x (c.cuts b))

def members (c : Cover d n adj vs) (x : Nat) : List Nat :=
  (c.home x).sites.filter (fun z => decide (c.tag z = c.tag x))

def closer (c : Cover d n adj vs) (x : Nat) : Option Nat :=
  if (c.tag x).2 < n then some (c.tag x).2 else none

theorem mem_members (c : Cover d n adj vs) (hy : y ∈ vs) :
    y ∈ c.members x ↔ c.tag y = c.tag x := by
  constructor
  · intro h; exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro e
    have bh : c.home y = c.home x := congrArg Prod.fst e
    exact List.mem_filter.mpr ⟨bh ▸ (c.home_spec hy).2, decide_eq_true e⟩

theorem members_size (c : Cover d n adj vs) (hx : x ∈ vs) :
    (c.members x).length < 2*d :=
  Nat.lt_of_le_of_lt (List.length_filter_le _ _) (c.valid _ (c.home_spec hx).1).size

theorem cut_actual (c : Cover d n adj vs) (hb : b ∈ c.blocks) {p : Nat}
    (hp : p ∈ c.cuts b) : p ∈ c.pivots := by
  obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp hp
  by_cases h : c.first x < n
  · have eq : c.price x = p := by simpa [proposal,h] using e
    exact eq ▸ (c.price_spec (c.member hb hx) h).2.2
  · simp [proposal,h] at e

private theorem tag_actual (c : Cover d n adj vs) (hx : x ∈ vs) (finite : (c.tag x).2 < n) :
    (c.tag x).2 ∈ c.pivots := by
  rcases above_source n x (c.cuts (c.home x)) with e | m
  · change (c.tag x).2 = n at e; omega
  · exact c.cut_actual (c.home_spec hx).1 m

/-- Each outgoing crossing has this one common purchased closer, bounding the whole lower bag. -/
theorem crossing (c : Cover d n adj vs) (bound : ∀ z ∈ vs, z < n)
    (hx : x ∈ vs) (hy : y ∈ vs) (xy : x<y) (edge : y∈adj x)
    (diff : c.tag x ≠ c.tag y) :
    ∃ p ∈ c.pivots, c.closer x = some p ∧ p ≤ y ∧ ∀ z ∈ c.members x, z ≤ p := by
  have yn := bound y hy
  have cap : (c.tag x).2 ≤ y := by
    by_cases same : c.home x = c.home y
    · by_cases before : y ≤ (c.tag x).2
      · have eq := above_stable (Nat.le_of_lt xy) before
        exact False.elim (diff (by simpa [tag,same] using congrArg (fun q => (c.home x,q)) eq))
      · omega
    · have ext : y ∈ c.exterior x := List.mem_filter.mpr ⟨edge, decide_eq_true ⟨xy,hy,same⟩⟩
      have fy : c.first x ≤ y := least_le n ext
      have finite := Nat.lt_of_le_of_lt fy yn
      have pr := c.price_spec hx finite
      have localCut : c.price x ∈ c.cuts (c.home x) :=
        List.mem_filterMap.mpr ⟨x, (c.home_spec hx).2, by simp [proposal, finite]⟩
      exact Nat.le_trans (above_le (Nat.le_of_lt pr.1) localCut) (Nat.le_trans pr.2.1 fy)
  have f := Nat.lt_of_le_of_lt cap yn
  refine ⟨(c.tag x).2, c.tag_actual hx f, by simp [closer,f], cap, ?_⟩
  intro z hz
  obtain ⟨inBlock, eq⟩ := List.mem_filter.mp hz
  have zv := c.member (c.home_spec hx).1 inBlock
  have zc : z ≤ (c.tag z).2 := above_self (Nat.le_of_lt (bound z zv)) _
  simpa [of_decide_eq_true eq] using zc

end Cover
end SSSP.OrderedGrouping

namespace SSSP.OrderedGrouping

/-- Both directed incidences of every input edge are preserved, including two for a loop. -/
def adjacency : List Incidence → Rows
  | [], _ => []
  | (a,b)::es, x =>
    (if x=a then [b] else []) ++ (if x=b then [a] else []) ++ adjacency es x

theorem adjacency_mem (es : List Incidence) (x y : Nat) :
    y ∈ adjacency es x ↔ (x,y) ∈ es ∨ (y,x) ∈ es := by
  induction es with
  | nil => simp [adjacency]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    by_cases xa : x=a <;> by_cases xb : x=b <;>
      simp [adjacency,xa,xb,ih,Prod.mk.injEq] <;> simp_all [or_assoc, or_left_comm, or_comm, eq_comm]

theorem adjacency_symm (es : List Incidence) : SymmetricRows (adjacency es) := by
  intro x y h
  exact (adjacency_mem es y x).mpr ((adjacency_mem es x y).mp h).symm

theorem Cover.purchase_bound (c : Cover d n adj vs) (hd : 0 < d) :
    c.pivots.length ≤ 2 * (vs.length / (2*d)) := by
  rcases c.charge with h | h
  · omega
  · let q := vs.length / (2*d)
    have mulpos : 0 < 2*d := Nat.mul_pos (by decide) hd
    have upper : vs.length < (q+1)*(2*d) :=
      (Nat.div_lt_iff_lt_mul mulpos).mp (Nat.lt_succ_self q)
    by_cases good : c.pivots.length ≤ 2*q
    · exact good
    · have enough : 2*(q+1) ≤ c.pivots.length+1 := by omega
      have ch := Nat.mul_le_mul_left d enough
      have e : d*(2*(q+1)) = (q+1)*(2*d) := by ac_rfl
      rw [e] at ch; omega

theorem Cover.class_spec (c : Cover d n adj vs) (hx : x ∈ vs) :
    x ∈ c.members x ∧ (c.members x).length < 2*d ∧
    ∀ z ∈ c.members x, z∈vs ∧ c.members z = c.members x ∧ c.closer z = c.closer x := by
  refine ⟨(c.mem_members hx).mpr rfl, c.members_size hx, ?_⟩
  intro z hz
  obtain ⟨stay,e⟩ := List.mem_filter.mp hz
  have eq := of_decide_eq_true e
  have homeEq : c.home z = c.home x := congrArg Prod.fst eq
  exact ⟨c.member (c.home_spec hx).1 stay, by simp [members, homeEq, eq], by simp [closer, eq]⟩

/-- The whole finite construction, for arbitrary input seed and adjacency order. -/
def run (n d : Nat) (hd : 0 < d) (es : List Incidence) (order : List Nat)
    (enum : order.Perm (List.range n)) : Cover d n (adjacency es) order :=
  terminalCover hd (adjacency es) (adjacency_symm es) order
    (enum.nodup_iff.mpr List.nodup_range) (fun _ h => List.mem_range.mp (enum.mem_iff.mp h))

/-- An executable ordered grouping theorem without hypotheses on the result or trace.
The edge list can contain loops and repeats. `order` specifies only the seed order. -/
theorem ordered_grouping (n d : Nat) (hd : 0 < d) (es : List Incidence) (order : List Nat)
    (enum : order.Perm (List.range n)) :
    let c := run n d hd es order enum
    c.pivots.Nodup ∧ (∀ p ∈ c.pivots, p ∈ order) ∧ c.pivots.length ≤ 2*(n/(2*d)) ∧
    c.reads = degreeSum (adjacency es) order ∧
    (∀ x ∈ order, x ∈ c.members x ∧ (c.members x).length < 2*d ∧
      ∀ z ∈ c.members x, z∈order ∧ c.members z = c.members x ∧ c.closer z = c.closer x) ∧
    (∀ x ∈ order, ∀ y ∈ order, x<y → ((x,y)∈es ∨ (y,x)∈es) → y ∉ c.members x →
      ∃ p ∈ c.pivots, c.closer x = some p ∧ p≤y ∧ ∀ z ∈ c.members x, z≤p) := by
  let c := run n d hd es order enum
  have bound : ∀ z ∈ order, z < n := fun _ h => List.mem_range.mp (enum.mem_iff.mp h)
  have card : order.length = n := by simpa using enum.length_eq
  refine ⟨c.distinct_purchases, c.purchased_vertices, by simpa [card] using c.purchase_bound hd,
          c.scan_count, fun x hx => c.class_spec hx, ?_⟩
  intro x hx y hy xy e diff
  exact c.crossing bound hx hy xy ((adjacency_mem es x y).mpr e)
    (fun eq => diff ((c.mem_members hy).mpr eq.symm))

/-- Removing the stable rank tie-break preserves the two inclusive numerical comparisons. -/
theorem Cover.numeric_crossing {Price : Type} [LE Price] (c : Cover d n adj vs)
    (value : Nat → Price) (monotone : ∀ x y, x ≤ y → value x ≤ value y)
    (bound : ∀ z ∈ vs, z < n) (hx : x ∈ vs) (hy : y ∈ vs) (xy : x<y)
    (edge : y∈adj x) (different : y ∉ c.members x) :
    ∃ p ∈ c.pivots, c.closer x = some p ∧ value p ≤ value y ∧
      ∀ z ∈ c.members x, value z ≤ value p := by
  obtain ⟨p,hp,cl,py,all⟩ := c.crossing bound hx hy xy edge
    (fun e => different ((c.mem_members hy).mpr e.symm))
  exact ⟨p,hp,cl,monotone _ _ py, fun z hz => monotone _ _ (all z hz)⟩

/-- A convenient directly evaluable entry point. Output consists of actual purchased ranks
and, for every vertex in order, the members of its own bag and its optional common closer. -/
def exampleOutput (n halfPred : Nat) (es : List Incidence) :=
  let c := run n (halfPred+1) (by omega) es (List.range n) (.refl _)
  (c.pivots, (List.range n).map fun x => (c.members x, c.closer x))

end SSSP.OrderedGrouping
