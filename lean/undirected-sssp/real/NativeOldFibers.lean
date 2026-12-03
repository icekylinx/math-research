import NativeOldRegistration

/-! Assemble finite old-copy fibers from numbered ordered roots. Each leaf
emits the roles anchored there. Stable direct-address bucketing preserves
the global depth-first order, including repeated registrations at one leaf. -/

noncomputable section

namespace UndirectedSSSP.NativeOldFibers

open scoped NNReal
open MarkTree (Site)
open NativeRoles (Address)
open NativeCopiedRows (Copy Placement)
open NativeOldRegistration (Fibers base)
open OrderedCuts (Location PairLe original rank)

variable {n c : Nat} {trees : Nat → MarkTree.Tree ℝ}

def leaves : (t : MarkTree.Tree ℝ) → List (Site t)
  | .vertex b => [.vertex b]
  | .join l _ r => (leaves l).map Site.left ++ (leaves r).map Site.right

theorem leaves_mem {t : MarkTree.Tree ℝ} (x : Site t) : x ∈ leaves t := by
  induction x with
  | vertex => simp [leaves]
  | left _ ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
  | right _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem leaves_ordered (t : MarkTree.Tree ℝ) : (leaves t).Pairwise (fun x y => rank x < rank y) := by
  induction t with
  | vertex => simp [leaves]
  | join l w r il ir =>
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr il,List.pairwise_map.mpr ?_,?_⟩
    · exact ir.imp (fun h => Nat.add_lt_add_left h _)
    · intro x hx y hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact (OrderedCuts.rank_lt a).trans_le (Nat.le_add_right _ _)

abbrev Marks (n : Nat) (trees : Nat → MarkTree.Tree ℝ) := ∀ i, Site (trees i) → List (Address n)
abbrev Entry (n : Nat) (trees : Nat → MarkTree.Tree ℝ) := Address n × Location trees

def atRoot (marks : Marks n trees) (i : Nat) : List (Entry n trees) :=
  (leaves (trees i)).flatMap fun x => (marks i x).map fun a => (base a,⟨i,x⟩)

def emitted (roots : Nat) (marks : Marks n trees) := (List.range roots).flatMap (atRoot marks)

private theorem atRoot_mem (marks : Marks n trees) (i : Nat) (e : Entry n trees) :
    e ∈ atRoot marks i ↔ ∃ x a, a ∈ marks i x ∧ e = (base a,⟨i,x⟩) := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp hx
    exact ⟨x,a,ha,eq.symm⟩
  · rintro ⟨x,a,ha,rfl⟩
    exact List.mem_flatMap.mpr ⟨x,leaves_mem x,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

private abbrev InOrder (x y : Entry n trees) := PairLe (original x.2) (original y.2)

private theorem atRoot_sorted (marks : Marks n trees) (i : Nat) :
    (atRoot marks i).Pairwise InOrder := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,(leaves_ordered (trees i)).imp ?_⟩
  · intro x _
    exact List.pairwise_map.mpr (List.pairwise_of_forall (fun _ _ => Or.inr ⟨rfl,le_rfl⟩))
  · intro x y before u hu v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact Or.inr ⟨rfl,before.le⟩

theorem emitted_sorted (roots : Nat) (marks : Marks n trees) : (emitted roots marks).Pairwise InOrder := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => atRoot_sorted marks i,List.pairwise_lt_range.imp ?_⟩
  intro i j before e he f hf
  obtain ⟨_,_,_,rfl⟩ := (atRoot_mem marks i _).mp he
  obtain ⟨_,_,_,rfl⟩ := (atRoot_mem marks j _).mp hf
  exact Or.inl before

def buckets (roots : Nat) (marks : Marks n trees) : Vector (Array (Location trees)) (8*n) :=
  (BusinessIndex.bucketed (fun e : Entry n trees => some e.1.index) (emitted roots marks)).map
    (fun es => (es.map Prod.snd).toArray)

def fiber (roots : Nat) (marks : Marks n trees) (a : Address n) :=
  (buckets roots marks).get a.index

private theorem fiber_read (roots : Nat) (marks : Marks n trees) (a : Address n) :
    (fiber roots marks a).toList =
      ((emitted roots marks).filter fun e => decide (e.1.index = a.index)).map Prod.snd := by
  let collect := BusinessIndex.bucketed (fun e : Entry n trees => some e.1.index) (emitted roots marks)
  have atIndex : fiber roots marks a = ((collect.get a.index).map Prod.snd).toArray :=
    Vector.getElem_map ..
  rw [atIndex,List.toList_toArray]
  dsimp only [collect]
  rw [BusinessIndex.bucketed_at]
  simp

theorem fiber_ordered (roots : Nat) (marks : Marks n trees) (a : Address n) :
    (fiber roots marks a).toList.Pairwise (fun x y => PairLe (original x) (original y)) := by
  rw [fiber_read]
  exact List.pairwise_map.mpr ((emitted_sorted roots marks).filter _)

theorem fiber_exact (roots : Nat) (marks : Marks n trees) (a : Address n) (loc : Location trees) :
    loc ∈ (fiber roots marks a).toList ↔
      ∃ i < roots, ∃ x, ∃ role ∈ marks i x, base role = a ∧ loc = ⟨i,x⟩ := by
  rw [fiber_read,List.mem_map]
  constructor
  · rintro ⟨e,mem,equal⟩
    obtain ⟨emittedAt,key⟩ := List.mem_filter.mp mem
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp emittedAt
    obtain ⟨x,role,atLeaf,rfl⟩ := (atRoot_mem marks i _).mp he
    exact ⟨i,List.mem_range.mp hi,x,role,atLeaf,NativeRoles.Address.index_injective
      (of_decide_eq_true key),equal.symm⟩
  · rintro ⟨i,hi,x,role,atLeaf,same,rfl⟩
    refine ⟨(base role,⟨i,x⟩),List.mem_filter.mpr ⟨?_,decide_eq_true (congrArg Address.index same)⟩,rfl⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,(atRoot_mem marks i _).mpr ⟨x,role,atLeaf,rfl⟩⟩

private def read (xs : Array (Location trees)) (fallback : Location trees) (i : Nat) : Location trees :=
  if nonempty : 0 < xs.size then xs[min i (xs.size-1)]'(by omega) else fallback

private theorem read_ordered (xs : Array (Location trees)) (fallback : Location trees)
    (sorted : xs.toList.Pairwise (fun x y => PairLe (original x) (original y))) {i j : Nat} (order : i ≤ j) :
    PairLe (original (read xs fallback i)) (original (read xs fallback j)) := by
  by_cases positive : 0 < xs.size
  · simp only [read,dite_eq_left positive]
    have bounded : min i (xs.size-1) ≤ min j (xs.size-1) := min_le_min_right _ order
    rcases lt_or_eq_of_le bounded with strict | equal
    · exact sorted.rel_getElem_of_lt (by simp; omega) (by simp; omega) strict
    · simp only [equal]
      exact Or.inr ⟨rfl,le_rfl⟩
  · simp only [read,dite_eq_right positive]
    exact Or.inr ⟨rfl,le_rfl⟩

/-- Slot count one or greater. Empty fibers use a dummy value only for total
address decoding. The physical live mask below excludes all their slots. -/
def fibers (roots : Nat) (marks : Marks n trees) (fallback : Location trees) (c : Nat)
    (bound : ∀ a, (fiber roots marks a).size ≤ c+1) : Fibers n (c+1) trees :=
  let table := buckets roots marks
  { last := fun a => ⟨(table.get a.index).size-1,by have := bound a; change (fiber roots marks a).size-1 < c+1; omega⟩
    location := fun a i => read (table.get a.index) fallback i.val
    ordered := fun a _ _ h => read_ordered _ _ (fiber_ordered roots marks a) h }

def layout (roots : Nat) (marks : Marks n trees) (fallback : Location trees) (c : Nat)
    (bound : ∀ a, (fiber roots marks a).size ≤ c+1) (container : Copy n (c+1) → Nat) : Placement n (c+1) :=
  let F := fibers roots marks fallback c bound
  let table := buckets roots marks
  { F.placement container with live := fun x => decide (x.slot.val < (table.get (base x.role).index).size) }

/-- The live slots of an actual role enumerate exactly its marks, including
the common old anchors of its clones. -/
theorem location_iff (roots : Nat) (marks : Marks n trees) (fallback : Location trees) (c : Nat)
    (bound : ∀ a, (fiber roots marks a).size ≤ c+1) (container : Copy n (c+1) → Nat)
    (a : Address n) (loc : Location trees) :
    (∃ i, (layout roots marks fallback c bound container).live ⟨a,i⟩ = true ∧
      (fibers roots marks fallback c bound).location (base a) i = loc) ↔
      ∃ j < roots, ∃ x, ∃ role ∈ marks j x, base role = base a ∧ loc = ⟨j,x⟩ := by
  rw [← fiber_exact roots marks (base a) loc,List.mem_iff_getElem]
  let xs := fiber roots marks (base a)
  have readAt (i : Fin (c+1)) (h : i.val < xs.size) :
      (fibers roots marks fallback c bound).location (base a) i = xs[i.val] := by
    change read xs fallback i.val = _
    simp [read,show 0 < xs.size by omega,Nat.min_eq_left (show i.val ≤ xs.size-1 by omega)]
  constructor
  · rintro ⟨i,live,val⟩
    have h : i.val < xs.size := of_decide_eq_true live
    exact ⟨i.val,by simpa [xs] using h,(readAt i h).symm.trans val⟩
  · rintro ⟨i,hi,eq⟩
    have h : i < xs.size := by simpa [xs] using hi
    let slot : Fin (c+1) := ⟨i,h.trans_le (bound _)⟩
    exact ⟨slot,decide_eq_true h,(readAt slot h).trans eq⟩

/-- Compute the necessary capacity from the actual buckets, retaining a
single decoding slot for an empty input. -/
def extra (roots : Nat) (marks : Marks n trees) : Nat :=
  ((buckets roots marks).toList.map Array.size).foldr max 0 - 1

theorem capacity_bound (roots : Nat) (marks : Marks n trees) (a : Address n) :
    (fiber roots marks a).size ≤ extra roots marks + 1 := by
  have maximum (sizes : List Nat) {v : Nat} (h : v ∈ sizes) : v ≤ sizes.foldr max 0 := by
    induction sizes with
    | nil => contradiction
    | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl | later
      · exact le_max_left _ _
      · exact (ih later).trans (le_max_right _ _)
  have mem : fiber roots marks a ∈ (buckets roots marks).toList := by
    apply List.mem_iff_getElem.mpr
    exact ⟨a.index.val,by simp, rfl⟩
  have bound := maximum _ (List.mem_map.mpr ⟨_,mem,rfl⟩ :
    (fiber roots marks a).size ∈ (buckets roots marks).toList.map Array.size)
  unfold extra
  omega

/-- The cursor-independent copied registration uses exactly the occupied old
fibers. Empty fibers have no live rows, including at the fallback location. -/
theorem common_registered {m b : Nat} {edges : NativeRoles.Edges n m} (roots : Nat)
    (marks : Marks n trees) (fallback : Location trees) (shape : ∀ i, OrderedCuts.Hierarchy (trees i))
    (container : Copy n (extra roots marks+1) → Nat) (ε : ℝ) (factor : ℝ≥0) (cache : NativeRoles.Table n b)
    (selected : NativeOldRegistration.Demand edges → Prop) (source : Address n)
    (generated : ∀ e, selected e → e.Generated factor cache)
    (occupied : ∀ e, selected e → 0 < (fiber roots marks e.tail).size ∧ 0 < (fiber roots marks e.head).size) :
    let F := fibers roots marks fallback _ (capacity_bound roots marks)
    let placed := layout roots marks fallback _ (capacity_bound roots marks) container
    (∀ {v} (w : Addresses.Word (NativeOldRegistration.Rows F ε factor cache selected) source v),
      ∃ a ≤ NativeOldRegistration.capacity F source v, Addresses.Lift 0 w a) →
    ∃ pick : Address n → Fin (extra roots marks+1), (pick source).val = 0 ∧
      ∀ e, selected e → Nonempty (Addresses.Word (NativeOldRegistration.Rows F ε factor cache selected) source e.tail) →
        NativeOldRegistration.InstalledAt F placed ε factor cache pick e := by
  intro F placed lifted
  obtain ⟨pick,zero,bounded,serves⟩ :=
    NativeOldRegistration.common_installed F shape container ε factor cache selected generated source lifted
  refine ⟨pick,zero,?_⟩
  intro e active reachable
  have present := occupied e active
  have live (a : Address n) (existsSlot : 0 < (fiber roots marks (base a)).size) :
      placed.live ⟨a,pick (base a)⟩ = true := by
    apply decide_eq_true
    have lim := bounded (base a)
    change (pick (base a)).val ≤ (fiber roots marks (base a)).size-1 at lim
    change (pick (base a)).val < (fiber roots marks (base a)).size
    omega
  apply NativeOldRegistration.installed_at F placed ε factor cache pick e (generated e active) _ _
    (serves e active reachable).1
  · cases e <;> exact live _ present.1
  · cases e <;> exact live _ present.2

end UndirectedSSSP.NativeOldFibers
