import NativeVirtualTree
import BodyRootVolume

/-! Sparse enumeration of the virtual containers from consecutive old
LCAs and the actual registered body/root groups. -/
namespace UndirectedSSSP.NativeVirtualRosters

open NativeVirtualTree (View build build_exact unique_site)
open MarkTree (Site)
open AffordablePlacement (Container)
open BarrierOrder (Before)

variable {g : MarkTree.Tree ℝ}

/-- The old container of the least common ancestor. A leaf paired with
itself returns its own container. -/
def lca : {g : MarkTree.Tree ℝ} → Site g → Site g → Container g
  | _, .vertex _, .vertex _ => .here
  | _, .left x, .left y => .left (lca x y)
  | _, .right x, .right y => .right (lca x y)
  | _, .left _, .right _ => .here
  | _, .right _, .left _ => .here

theorem lca_self (x : Site g) : lca x x = Container.leaf x := by
  induction x with
  | vertex => rfl
  | left x ih => exact congrArg Container.left ih
  | right x ih => exact congrArg Container.right ih

theorem lca_comm (x y : Site g) : lca x y = lca y x := by
  induction g with
  | vertex => cases x; cases y; rfl
  | join l w r il ir =>
    cases x <;> cases y <;> first | exact congrArg Container.left (il _ _) |
      exact congrArg Container.right (ir _ _) | rfl

theorem lca_lift (v : View g) (x y : Site v.tree) :
    lca (v.site x) (v.site y) = v.node (lca x y) := by
  induction v with
  | leaf => rfl
  | left a ia => exact congrArg Container.left (ia x y)
  | right b ib => exact congrArg Container.right (ib x y)
  | fork a b ia ib =>
    cases x <;> cases y <;> first | exact congrArg Container.left (ia _ _) |
      exact congrArg Container.right (ib _ _) | rfl

private theorem lca_attained (c : Container g) : ∃ x y : Site g, lca x y = c := by
  induction g with
  | vertex m =>
    cases c
    exact ⟨.vertex m,.vertex m,rfl⟩
  | join l w r il ir =>
    cases c with
    | here => exact ⟨.left (MarkTree.root l),.right (MarkTree.root r),rfl⟩
    | left c =>
      obtain ⟨x,y,eq⟩ := il c
      exact ⟨.left x,.left y,congrArg Container.left eq⟩
    | right c =>
      obtain ⟨x,y,eq⟩ := ir c
      exact ⟨.right x,.right y,congrArg Container.right eq⟩

/-- An intermediate leaf in depth-first order belongs to one of the two
children at which the outer pair first separates. -/
theorem lca_between (x y z : Site g) (xy : Before x y) (yz : Before y z) :
    lca x z = lca x y ∨ lca x z = lca y z := by
  induction g with
  | vertex => cases x; cases y; cases z; exact Or.inl rfl
  | join l w r il ir =>
    cases x <;> cases y <;> cases z
    · exact (il _ _ _ xy yz).imp (congrArg Container.left) (congrArg Container.left)
    · exact Or.inr rfl
    · exact False.elim yz
    · exact Or.inl rfl
    · exact False.elim xy
    · exact False.elim xy
    · exact False.elim yz
    · exact (ir _ _ _ xy yz).imp (congrArg Container.right) (congrArg Container.right)

private def neighborsFrom (query : α → α → β) (first : α) : List α → List β
  | [] => []
  | next :: rest => query first next :: neighborsFrom query next rest

/-- The sparse pass makes one LCA query between each two consecutive bases.
A caller may supply preindexed LCA reads on the whole old root. -/
def neighborNodes (query : α → α → β) : List α → List β
  | [] => []
  | first :: rest => neighborsFrom query first rest

theorem neighborNodes_map (query : β → β → γ) (f : α → β) (xs : List α) :
    neighborNodes query (xs.map f) = neighborNodes (fun a b => query (f a) (f b)) xs := by
  have mapped (first : α) (tail : List α) : neighborsFrom query (f first) (tail.map f) =
      neighborsFrom (fun a b => query (f a) (f b)) first tail := by
    induction tail generalizing first with
    | nil => rfl
    | cons next rest ih => exact congrArg (List.cons _) (ih next)
  cases xs with
  | nil => rfl
  | cons first tail => exact mapped first tail

private theorem neighbor_tail (query : α → α → β) (x : α) (xs : List α) :
    neighborNodes query xs ⊆ neighborNodes query (x::xs) := by
  cases xs with
  | nil => exact fun _ impossible => (List.not_mem_nil impossible).elim
  | cons y ys => exact fun _ mem => List.mem_cons_of_mem _ mem

private theorem neighbor_source (query : α → α → β) (first : α) (xs : List α) {v : β}
    (found : v ∈ neighborsFrom query first xs) :
    ∃ x ∈ first :: xs, ∃ y ∈ first :: xs, query x y = v := by
  induction xs generalizing first with
  | nil => cases found
  | cons next rest ih =>
    rcases List.mem_cons.mp found with rfl | tail
    · exact ⟨first,List.mem_cons_self,next,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
    · obtain ⟨x,hx,y,hy,eq⟩ := ih next tail
      exact ⟨x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,eq⟩

private theorem first_neighbor (first : Site g) (xs : List (Site g)) (sort : (first::xs).Pairwise Before)
    {last : Site g} (present : last ∈ xs) :
    lca first last ∈ neighborsFrom lca first xs := by
  induction xs generalizing first with
  | nil => cases present
  | cons next rest ih =>
    by_cases same : last = next
    · subst last
      exact List.mem_cons_self
    · have later := (List.mem_cons.mp present).resolve_left same
      obtain ⟨fromFirst,tailSort⟩ := List.pairwise_cons.mp sort
      rcases lca_between first next last (fromFirst _ List.mem_cons_self)
          ((List.pairwise_cons.mp tailSort).1 _ later) with left | right
      · exact List.mem_cons.mpr (.inl left)
      · rw [right]
        exact List.mem_cons_of_mem _ (ih next tailSort later)

theorem consecutive_lca (xs : List (Site g)) (sort : xs.Pairwise Before) {x y : Site g}
    (hx : x ∈ xs) (hy : y ∈ xs) (different : x ≠ y) :
    lca x y ∈ neighborNodes lca xs := by
  induction xs with
  | nil => cases hx
  | cons first rest ih =>
    rcases List.mem_cons.mp hx with rfl | tailX
    · exact first_neighbor _ _ sort ((List.mem_cons.mp hy).resolve_left (Ne.symm different))
    rcases List.mem_cons.mp hy with rfl | tailY
    · rw [lca_comm]
      exact first_neighbor _ _ sort tailX
    · exact neighbor_tail _ _ _ (ih (List.pairwise_cons.mp sort).2 tailX tailY)

/-- Candidate old nodes for the body/root virtual tree. The bound counts
repeated roles and repeated candidates before deduplication. -/
def nodeRoster (query : Site g → Site g → Container g) (xs : List (Site g)) : List (Container g) :=
  xs.map Container.leaf ++ neighborNodes query xs

theorem neighborNodes_length (query : α → α → β) (xs : List α) :
    (neighborNodes query xs).length = xs.length - 1 := by
  have count (first : α) (tail : List α) : (neighborsFrom query first tail).length = tail.length := by
    induction tail generalizing first with
    | nil => rfl
    | cons next rest ih => exact congrArg Nat.succ (ih next)
  cases xs with
  | nil => rfl
  | cons first tail => exact count first tail

theorem nodeRoster_size (query : Site g → Site g → Container g) (xs : List (Site g)) :
    (nodeRoster query xs).length = xs.length + (xs.length - 1) := by
  simp only [nodeRoster,List.length_append,List.length_map,neighborNodes_length]

/-- On a DFS-ordered input roster the sparse pass lists exactly the old
nodes of the virtual tree. This includes the empty/one-base boundary and
arbitrary co-located role records. -/
theorem nodeRoster_exact (xs : List (Site g)) {v : View g} (built : build g xs = some v)
    (sort : xs.Pairwise Before) (query : Site g → Site g → Container g)
    (reads : ∀ x y, query x y = lca x y) (c : Container g) :
    c ∈ nodeRoster query xs ↔ ∃ d, v.node d = c := by
  have queryEq : query = lca := funext (fun x => funext (reads x))
  subst query
  have present (x : Site v.tree) : v.site x ∈ xs := by
    apply (build_exact _ _ _).mp
    rw [built]
    exact ⟨x,rfl⟩
  constructor
  · intro hit
    rcases List.mem_append.mp hit with base | branch
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp base
      obtain ⟨i,hi,_⟩ := unique_site xs built x hx
      exact ⟨lca i i,(lca_lift v i i).symm.trans (hi ▸ lca_self _)⟩
    · obtain ⟨x,hx,y,hy,eq⟩ : ∃ x ∈ xs, ∃ y ∈ xs, lca x y = c := by
        cases xs with
        | nil => cases branch
        | cons first rest => exact neighbor_source lca first rest branch
      obtain ⟨i,rfl,_⟩ := unique_site xs built x hx
      obtain ⟨j,rfl,_⟩ := unique_site xs built y hy
      exact ⟨lca i j,(lca_lift v i j).symm.trans eq⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨x,y,rfl⟩ := lca_attained d
    rw [←lca_lift]
    by_cases same : x = y
    · subst y
      rw [lca_self]
      exact List.mem_append_left _ (List.mem_map_of_mem (present x))
    · exact List.mem_append_right _ (consecutive_lca xs sort (present x) (present y) (fun eq => same (v.injective eq)))

section Occupied

open BodyRootVolume (RoleId Run Ticket fromOwners)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)

variable {n c b r : Nat} (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
  {trees : Fin r → MarkTree.Tree ℝ}
  (base : ∀ id j, root id = some j → Site (trees j))

private theorem member_root {part : Run (Ticket n c b r)} (occupied : part ∈ (fromOwners owner root).groups)
    {t : Ticket n c b r} (member : t ∈ part.members) : root t.id = some part.first.root := by
  have registered := (BodyRootVolume.volume_partition owner root).mem_iff.mp
    (List.mem_flatMap.mpr ⟨part,occupied,member⟩)
  have atRoot := (BodyRootVolume.ticket_registration owner root registered).2
  have same := congrArg Prod.snd (BodyRootVolume.collect_group_identifies _ occupied member)
  exact atRoot.trans (congrArg some same)

/-- The occupied body/root run supplies the retained role IDs. Each one
reads its site from the same old root, even when several roles coincide. -/
def bases (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups) :
    List (RoleId n c × Site (trees part.first.root)) :=
  part.members.attach.map (fun t => (t.val.id,base t.val.id part.first.root
    (member_root owner root occupied t.property)))

theorem bases_ids (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups) :
    (bases owner root base part occupied).map Prod.fst = part.members.map Ticket.id := by
  simp [bases,List.map_map,Function.comp_def]

/-- Sort the registered rows by one precomputed integer depth-first
coordinate per base. The second result counts comparisons. -/
def ordered (index : Site g → Nat) (rows : List (RoleId n c × Site g)) :
    List (RoleId n c × Site g) × Nat :=
  sort (fun x y => decide (index x.2 ≤ index y.2)) rows

theorem ordered_perm (index : Site g → Nat) (rows : List (RoleId n c × Site g)) :
    (ordered index rows).1.Perm rows := by
  rw [ordered,sort_correct]
  exact List.mergeSort_perm _ _

theorem ordered_dfs (index : Site g → Nat) (dfs : ∀ x, index x = AffordablePlacement.oldSlot x)
    (rows : List (RoleId n c × Site g)) : ((ordered index rows).1.map Prod.snd).Pairwise Before := by
  let le := fun a b : RoleId n c × Site g => decide (index a.2 ≤ index b.2)
  have trans (a b c : RoleId n c × Site g) (ab : le a b = true) (bc : le b c = true) : le a c = true :=
    decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc))
  have total (a b : RoleId n c × Site g) : (le a b || le b a) = true := by
    simpa only [le,Bool.or_eq_true,decide_eq_true_eq] using le_total (index a.2) (index b.2)
  apply List.pairwise_map.mpr
  rw [ordered,sort_correct]
  apply (List.pairwise_mergeSort trans total rows).imp
  intro a b ab
  apply (AffordablePlacement.original_order _ _).mpr
  simpa only [le,decide_eq_true_eq,dfs] using ab

/-- Sparse candidates for one actual group. Sorting keeps complete role
records, so equal old bases retain all their separate physical IDs. -/
def candidates (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups)
    (index : Site (trees part.first.root) → Nat)
    (query : Site (trees part.first.root) → Site (trees part.first.root) → Container (trees part.first.root)) :=
  let rows := ordered index (bases owner root base part occupied)
  nodeRoster query (rows.1.map Prod.snd)

theorem candidates_size (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups)
    (index : Site (trees part.first.root) → Nat)
    (query : Site (trees part.first.root) → Site (trees part.first.root) → Container (trees part.first.root)) :
    (candidates owner root base part occupied index query).length + 1 = 2 * part.members.length := by
  rw [candidates,nodeRoster_size,List.length_map,(ordered_perm _ _).length_eq]
  simp [bases,Run.members,Nat.two_mul,Nat.add_comm,Nat.add_left_comm]

theorem candidates_exact (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups)
    (index : Site (trees part.first.root) → Nat) (dfs : ∀ x, index x = AffordablePlacement.oldSlot x)
    (query : Site (trees part.first.root) → Site (trees part.first.root) → Container (trees part.first.root))
    (reads : ∀ x y, query x y = lca x y) {v : View (trees part.first.root)}
    (built : build _ ((ordered index (bases owner root base part occupied)).1.map Prod.snd) = some v)
    (d : Container (trees part.first.root)) :
    d ∈ candidates owner root base part occupied index query ↔ ∃ a, v.node a = d :=
  nodeRoster_exact _ built (ordered_dfs _ dfs _) _ reads d

theorem group_sort_work (part : Run (Ticket n c b r)) (occupied : part ∈ (fromOwners owner root).groups)
    (index : Site (trees part.first.root) → Nat) :
    (ordered index (bases owner root base part occupied)).2 ≤
      part.members.length * Accounting.bits part.members.length := by
  have count : (bases owner root base part occupied).length = part.members.length := by simp [bases]
  unfold ordered
  have measured := sort_comparisons (fun a b : RoleId n c × Site (trees part.first.root) =>
    decide (index a.2 ≤ index b.2)) (Accounting.bits part.members.length) (bases owner root base part occupied)
    (count.trans_le (Nat.lt_log2_self.le))
  simpa only [count] using measured

/-- Sum the actual emitted old entries and adjacent LCAs over all occupied
body/root pairs. No array indexed by every pair is required. -/
theorem candidate_volume (index : ∀ j, Site (trees j) → Nat)
    (query : ∀ j, Site (trees j) → Site (trees j) → Container (trees j)) :
    ((fromOwners owner root).groups.attach.map (fun p =>
      (candidates owner root base p.val p.property (index p.val.first.root) (query p.val.first.root)).length)).sum
      ≤ 2 * (c*n) := by
  let groups := (fromOwners owner root).groups
  have count (xs : List {p // p ∈ groups}) :
      (xs.map (fun p => (candidates owner root base p.val p.property (index p.val.first.root)
        (query p.val.first.root)).length)).sum ≤ 2 * (xs.map (fun p => p.val.members.length)).sum := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have eq := candidates_size owner root base p.val p.property (index p.val.first.root) (query p.val.first.root)
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  apply (count groups.attach).trans
  have mass : (groups.attach.map (fun p => p.val.members.length)).sum ≤ c*n := by
    simpa [groups] using BodyRootVolume.volume_sum owner root
  exact Nat.mul_le_mul_left 2 mass

end Occupied

end UndirectedSSSP.NativeVirtualRosters
