import NativeClockLCA
import NativeVirtualParents

/-! Share one prepared old-clock Euler index per root. Body rosters cache
leaf offsets before sorting and adjacency queries. Copied physical rows use
a dense address table to test their two old endpoints. -/
noncomputable section

namespace UndirectedSSSP.NativeClockQueries

open MarkTree (Site)
open BarrierOrder (Before)
open AffordablePlacement (Container)
open NativeClockLCA (Index offset prepare query)
open NativeVirtualRosters (lca nodeRoster neighborNodes)
open NativeVirtualParents (Times Assembly)
open NativeOldRegistration (Fibers localTest)
open scoped NNReal

variable {g : MarkTree.Tree ℝ}

private theorem local_formula (fee : ℝ) (x y : Site g) :
    (if offset x ≤ offset y then true else decide ((lca x y).height ≤ fee)) = localTest fee x y := by
  induction g with
  | vertex => cases x; cases y; simp [localTest]
  | join l w r il ir =>
    cases x <;> cases y
    · simpa only [offset,Nat.add_le_add_iff_left,lca,Container.height,localTest] using il _ _
    · rename_i a b
      have cross : offset (Site.left (w := w) (r := r) a) ≤ offset (Site.right b) := (NativeClockLCA.offset_before _ _).mpr trivial
      rw [ite_eq_left cross]
      rfl
    · have := NativeClockLCA.offset_lt (‹Site l›)
      simp only [offset,lca,Container.height,BarrierOrder.unit,localTest]
      rw [ite_eq_right (by omega)]
    · simpa only [offset,Nat.add_le_add_iff_left,lca,Container.height,localTest] using ir _ _

/-- The order comparison discharges a forward pair immediately. A reverse
pair reads the old LCA unit once, also when its fee is negative. -/
def localFee (idx : Index g) (fee : ℝ) (i j : Nat) : Bool :=
  if i ≤ j then true else decide ((query idx i j).2 ≤ fee)

theorem localFee_exact (fee : ℝ) (x y : Site g) :
    localFee (prepare g) fee (offset x) (offset y) = localTest fee x y := by
  unfold localFee
  rw [NativeClockLCA.query_correct]
  exact local_formula fee x y

/-- The finite shared root vector prepares each calendar index once. -/
structure Bank {r : Nat} (trees : Fin r → MarkTree.Tree ℝ) where
  data : Vector ((j : Fin r) × Index (trees j)) r
  named : ∀ j, (data.get j).1 = j

def makeBank {r : Nat} (trees : Fin r → MarkTree.Tree ℝ) : Bank trees where
  data := Vector.ofFn (fun j => ⟨j,prepare (trees j)⟩)
  named j := by rw [show (Vector.ofFn (fun i : Fin r => (⟨i,prepare (trees i)⟩ :
    (k : Fin r) × Index (trees k)))).get j = ⟨j,prepare (trees j)⟩ from Vector.getElem_ofFn j.isLt]

def Bank.get {r : Nat} {trees : Fin r → MarkTree.Tree ℝ} (bank : Bank trees) (j : Fin r) : Index (trees j) :=
  bank.named j ▸ (bank.data.get j).2

private theorem bank_at {r : Nat} (trees : Fin r → MarkTree.Tree ℝ) (j : Fin r) :
    (makeBank trees).get j = prepare (trees j) := by
  have retag (p : (i : Fin r) × Index (trees i)) (eq : p = ⟨j,prepare (trees j)⟩)
      (root : p.1 = j) : (root ▸ p.2) = prepare (trees j) := by
    subst p
    rfl
  exact retag _ (Vector.getElem_ofFn j.isLt) _

/-- A local physical test only needs the finite endpoints' integer offsets
and the selected root index. It is independent of the types of leaf names. -/
def forestFee {r : Nat} {trees : Fin r → MarkTree.Tree ℝ} (roots : Bank trees) (fee : ℝ)
    (a b : Nat × Nat) : Bool :=
  if a.1 = b.1 then
    if yes : a.1 < r then localFee (roots.get ⟨a.1,yes⟩) fee a.2 b.2 else false
  else decide (a.1 < b.1)

def encode {trees : Nat → MarkTree.Tree ℝ} (x : OrderedCuts.Location trees) : Nat × Nat :=
  (x.tree,offset x.site)

theorem forestFee_exact {trees : Nat → MarkTree.Tree ℝ} (r : Nat) (fee : ℝ)
    (x y : OrderedCuts.Location trees) (fits : x.tree < r) :
    forestFee (makeBank (fun j : Fin r => trees j.val)) fee (encode x) (encode y) =
      NativeOldRegistration.test fee x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change i < r at fits
  by_cases same : i = j
  · subst j
    simp only [forestFee,encode,NativeOldRegistration.test,ite_true,dite_true,dite_eq_left fits,bank_at]
    exact localFee_exact _ _ _
  · simp [forestFee,encode,NativeOldRegistration.test,same]
    rfl

section Copied

open NativeRoles (Address Edges Table)
open NativeCopiedRows (Placement Registered)
variable {n c b m : Nat} {edges : Edges n m} {trees : Nat → MarkTree.Tree ℝ}

/-- One direct-address offset per role and clock slot. Its old site and the
possibly long path to that site are inspected only while filling the table. -/
def addresses (F : Fibers n c trees) : Vector (Vector (Nat × Nat) c) (8*n) :=
  Vector.ofFn fun i =>
    let fallback : Fin n := ⟨i.val/8,by have := i.isLt; omega⟩
    let a := Address.decode fallback i.val
    Vector.ofFn fun j => encode (F.location a j)

theorem addresses_read (F : Fibers n c trees) (a : Address n) (j : Fin c) :
    ((addresses F).get a.index).get j = encode (F.location a j) := by
  change ((addresses F)[a.index.val])[j.val] = _
  simp only [addresses,Vector.getElem_ofFn,Address.decode_index]

def permits {r : Nat} (bank : Bank (fun j : Fin r => trees j.val))
    (entries : Vector (Vector (Nat × Nat) c) (8*n)) (ε : ℝ) (factor : ℝ≥0) (cache : Table n b)
    (row : Registered edges c) : Bool :=
  forestFee bank (NativeDelays.operation ε factor cache row.op).barrier
    ((entries.get (NativeOldRegistration.base row.op.tail).index).get row.fromSlot)
    ((entries.get (NativeOldRegistration.base row.op.head).index).get row.toSlot)

theorem permits_exact (F : Fibers n c trees) (r : Nat) (fits : ∀ a j, (F.location a j).tree < r)
    (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) (row : Registered edges c) :
    permits (makeBank (fun j : Fin r => trees j.val)) (addresses F) ε factor cache row =
      NativeOldRegistration.permits F ε factor cache row := by
  unfold permits NativeOldRegistration.permits
  rw [addresses_read,addresses_read]
  exact forestFee_exact r _ _ _ (fits _ _)

/-- The full numbered register has the same duplicates, dispatch-specific
launch slots, and input order as the old recursive test. -/
theorem register_exact (F : Fibers n c trees) (r : Nat) (fits : ∀ a j, (F.location a j).tree < r)
    (ε : ℝ) (factor : ℝ≥0) (cache : Table n b) (layout : Placement n c) :
    NativeCopiedRows.register (NativeRoles.operations edges cache factor) layout
      (permits (makeBank (fun j : Fin r => trees j.val)) (addresses F) ε factor cache) =
    NativeCopiedRows.register (NativeRoles.operations edges cache factor) layout
      (NativeOldRegistration.permits F ε factor cache) := by
  rw [funext (permits_exact (edges := edges) F r fits ε factor cache)]

end Copied

section Bodies

open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)

structure Anchor (A : Type*) (g : MarkTree.Tree ℝ) where
  role : A
  site : Site g
  pos : Nat
  present : pos = offset site

def anchor (row : A × Site g) : Anchor A g := ⟨row.1,row.2,offset row.2,rfl⟩

private def anchorLE (a b : Anchor A g) := decide (a.pos ≤ b.pos)

def sortAnchors (rows : List (A × Site g)) : List (Anchor A g) × Nat :=
  sort anchorLE (rows.map anchor)

theorem sortAnchors_perm (rows : List (A × Site g)) : (sortAnchors rows).1.Perm (rows.map anchor) := by
  rw [sortAnchors,sort_correct]
  exact List.mergeSort_perm _ _

theorem sortAnchors_dfs (rows : List (A × Site g)) :
    ((sortAnchors rows).1.map Anchor.site).Pairwise Before := by
  have trans (a b c : Anchor A g) (h : anchorLE a b = true) (k : anchorLE b c = true) : anchorLE a c = true :=
    decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k))
  have total (a b : Anchor A g) : (anchorLE a b || anchorLE b a) = true := by
    simpa only [anchorLE,Bool.or_eq_true,decide_eq_true_eq] using le_total a.pos b.pos
  rw [sortAnchors,sort_correct,List.pairwise_map]
  apply (List.pairwise_mergeSort trans total _).imp
  intro a b ab
  apply (NativeClockLCA.offset_before _ _).mp
  simpa only [anchorLE,decide_eq_true_eq,a.present,b.present] using ab

/-- The sorted nodes carry every offset needed by the neighboring RMQ
reads. No path inspection occurs in the adjacency pass. -/
def joins (idx : Index g) (xs : List (Anchor A g)) : List (Container g) :=
  neighborNodes (fun a b => (query idx a.pos b.pos).1) xs

def candidates (idx : Index g) (xs : List (Anchor A g)) : List (Container g) :=
  xs.map (fun x => Container.leaf x.site) ++ joins idx xs

theorem candidates_eq (xs : List (Anchor A g)) :
    candidates (prepare g) xs = nodeRoster lca (xs.map Anchor.site) := by
  rw [candidates,joins,nodeRoster,List.map_map,NativeVirtualRosters.neighborNodes_map]
  have queries : (fun a b : Anchor A g => (query (prepare g) a.pos b.pos).1) = fun a b => lca a.site b.site := by
    funext a b
    rw [a.present,b.present,NativeClockLCA.query_correct]
  rw [queries]
  rfl

structure Body (A : Type*) (g : MarkTree.Tree ℝ) where
  anchors : List (Anchor A g)
  parents : Assembly g
  sortTests : Nat

def assemble (idx : Index g) (times : Times g) (rows : List (A × Site g)) : Body A g :=
  let sorted := sortAnchors rows
  ⟨sorted.1,NativeVirtualParents.assemble times (candidates idx sorted.1),sorted.2⟩

theorem assemble_ids (idx : Index g) (times : Times g) (rows : List (A × Site g)) :
    ((assemble idx times rows).anchors.map Anchor.role).Perm (rows.map Prod.fst) := by
  change ((sortAnchors rows).1.map Anchor.role).Perm (rows.map Prod.fst)
  simpa only [List.map_map,Function.comp_def,anchor] using (sortAnchors_perm rows).map Anchor.role

theorem assemble_ancestry (times : Times g) (rows : List (A × Site g)) {v : NativeVirtualTree.View g}
    (built : NativeVirtualTree.build g ((sortAnchors rows).1.map Anchor.site) = some v)
    (c d : Container v.tree) :
    Relation.ReflTransGen (NativeVirtualParents.Parent (assemble (prepare g) times rows).parents.parents)
      (times.record (v.node c)) (times.record (v.node d)) ↔ c.Nested d := by
  change Relation.ReflTransGen
    (NativeVirtualParents.Parent (NativeVirtualParents.assemble times (candidates (prepare g) _)).parents) _ _ ↔ _
  rw [candidates_eq]
  exact NativeVirtualParents.virtual_ancestry times _ built (sortAnchors_dfs rows) lca (fun _ _ => rfl) c d

/-- Compile the actual occupied body/root pair from its original role IDs
and the root's single shared RMQ vector entry. -/
def fromGroup {n c b r : Nat} (owner : Vector (Option (Fin b)) n)
    (root : BodyRootVolume.RoleId n c → Option (Fin r)) {trees : Fin r → MarkTree.Tree ℝ}
    (roots : Bank trees) (intervals : ∀ j, Times (trees j)) (base : ∀ id j, root id = some j → Site (trees j))
    (part : BodyRootVolume.Run (BodyRootVolume.Ticket n c b r)) (used : part ∈ (BodyRootVolume.fromOwners owner root).groups) :
    Body (BodyRootVolume.RoleId n c) (trees part.first.root) :=
  assemble (roots.get part.first.root) (intervals part.first.root) (NativeVirtualRosters.bases owner root base part used)

theorem fromGroup_ancestry {n c b r : Nat} (owner : Vector (Option (Fin b)) n)
    (root : BodyRootVolume.RoleId n c → Option (Fin r)) {trees : Fin r → MarkTree.Tree ℝ}
    (intervals : ∀ j, Times (trees j)) (base : ∀ id j, root id = some j → Site (trees j))
    (part : BodyRootVolume.Run (BodyRootVolume.Ticket n c b r)) (used : part ∈ (BodyRootVolume.fromOwners owner root).groups)
    {v : NativeVirtualTree.View (trees part.first.root)}
    (built : NativeVirtualTree.build _ ((sortAnchors (NativeVirtualRosters.bases owner root base part used)).1.map Anchor.site) = some v)
    (c d : Container v.tree) :
    Relation.ReflTransGen (NativeVirtualParents.Parent
      (fromGroup owner root (makeBank trees) intervals base part used).parents.parents)
      ((intervals part.first.root).record (v.node c)) ((intervals part.first.root).record (v.node d)) ↔ c.Nested d := by
  rw [fromGroup,bank_at]
  exact assemble_ancestry _ _ built c d

/-- Across the occupied body/root groups, each role after the first in its
group contributes one indexed LCA call. This counts repeated old sites
separately when the physical roles coincide there. -/
theorem forest_queries {n c b r : Nat} (owner : Vector (Option (Fin b)) n)
    (root : BodyRootVolume.RoleId n c → Option (Fin r)) {trees : Fin r → MarkTree.Tree ℝ}
    (roots : Bank trees) (base : ∀ id j, root id = some j → Site (trees j)) :
    let parts := (BodyRootVolume.fromOwners owner root).groups
    let calls := parts.attach.map fun p =>
      (joins (roots.get p.val.first.root) (sortAnchors
        (NativeVirtualRosters.bases owner root base p.val p.property)).1).length
    calls.sum + parts.length = (BodyRootVolume.tickets owner root).length ∧
      calls.sum + parts.length ≤ c*n := by
  intro parts calls
  have count (xs : List {p // p ∈ parts}) :
      (xs.map (fun p => (joins (roots.get p.val.first.root) (sortAnchors
        (NativeVirtualRosters.bases owner root base p.val p.property)).1).length)).sum + xs.length =
        (xs.map (fun p => p.val.members.length)).sum := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      have number : (sortAnchors (NativeVirtualRosters.bases owner root base p.val p.property)).1.length =
          p.val.members.length := (sortAnchors_perm _).length_eq.trans (by simp [NativeVirtualRosters.bases])
      have nonempty : 0 < p.val.members.length := by simp [BodyRootVolume.Run.members]
      simp only [List.map_cons,List.length_cons,List.sum_cons,joins,NativeVirtualRosters.neighborNodes_length]
      simp only [joins,NativeVirtualRosters.neighborNodes_length] at ih
      omega
  have total : calls.sum + parts.length = (parts.map (fun p => p.members.length)).sum := by
    simpa [calls] using count parts.attach
  have mass := (BodyRootVolume.volume_partition owner root).length_eq
  rw [List.length_flatMap] at mass
  exact ⟨total.trans mass,total.trans_le (BodyRootVolume.volume_sum owner root)⟩

end Bodies

end UndirectedSSSP.NativeClockQueries
