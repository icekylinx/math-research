import SSSP.GroupingRefinement
import RealGroupingGuard
import OriginalRows
import GroupingFIFO
import IndexedGroupingFinish
import IndexedGroupingGrowth

/-! Old labels and original vertex identifiers give the comparison oracle used
by ordered grouping. A proof-only numbering transports the existing rank-based
certificate to the native result. -/

namespace UndirectedSSSP.NativeGrouping

open SSSP.OrderedGrouping

variable {n m : Nat} {D : Type u} [LinearOrder D]

def key (prices : Fin n → D) (x : Fin n) : Lex (D × Fin n) := toLex (prices x, x)

def before (prices : Fin n → D) (x y : Fin n) : Bool := decide (key prices x < key prices y)

theorem before_eq_true (prices : Fin n → D) (x y : Fin n) :
    before prices x y = true ↔ prices x < prices y ∨ prices x = prices y ∧ x < y :=
  by simp [before, key, Prod.Lex.lt_iff]

omit [LinearOrder D] in
private theorem key_injective (prices : Fin n → D) : Function.Injective (key prices) := by
  intro x y h
  exact congrArg (fun k : Lex (D × Fin n) => (ofLex k).2) h

private def predecessors (prices : Fin n → D) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => key prices y < key prices x

private theorem predecessors_strict (prices : Fin n → D) {x y : Fin n}
    (h : key prices x < key prices y) : predecessors prices x ⊂ predecessors prices y := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro z hz
    simp [predecessors] at hz ⊢
    exact hz.trans h
  · intro e
    have mem : x ∈ predecessors prices y := by simpa [predecessors] using h
    rw [← e] at mem
    simp [predecessors] at mem

private def rank (prices : Fin n → D) (x : Fin n) : Fin n :=
  ⟨(predecessors prices x).card, by
    have strict : predecessors prices x ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, ?_⟩
      intro e
      have mem : x ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ x
      rw [← e] at mem
      simp [predecessors] at mem
    simpa using Finset.card_lt_card strict⟩

private theorem rank_lt (prices : Fin n → D) {x y : Fin n} :
    rank prices x < rank prices y ↔ key prices x < key prices y := by
  have forward : ∀ {x y}, key prices x < key prices y → rank prices x < rank prices y :=
    fun h => Finset.card_lt_card (predecessors_strict prices h)
  refine ⟨fun h => ?_, forward⟩
  rcases lt_trichotomy (key prices x) (key prices y) with hxy | eq | hyx
  · exact hxy
  · have xy := key_injective prices eq
    subst y
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (forward hyx)).elim

private theorem rank_injective (prices : Fin n → D) : Function.Injective (rank prices) := by
  intro x y e
  apply key_injective prices
  apply le_antisymm <;> apply le_of_not_gt
  · intro h
    exact (ne_of_lt ((rank_lt prices).2 h)) e.symm
  · intro h
    exact (ne_of_lt ((rank_lt prices).2 h)) e

/-- Semantic numbering used to state the transport theorem. -/
noncomputable def order (prices : Fin n → D) : Fin n ≃ Fin n :=
  Equiv.ofBijective (rank prices)
    ⟨rank_injective prices, Finite.surjective_of_injective (rank_injective prices)⟩

def number (prices : Fin n → D) (x : Fin n) : Nat := (rank prices x).val

theorem number_bound (prices : Fin n → D) (x : Fin n) : number prices x < n :=
  (rank prices x).isLt

theorem number_injective (prices : Fin n → D) : Function.Injective (number prices) :=
  fun _ _ h => rank_injective prices (Fin.ext h)

theorem embedding (prices : Fin n → D) :
    Comparison.Embedding (number prices) (before prices) Refinement.natLT where
  injective := fun h => number_injective prices h
  compares x y := by
    unfold Refinement.natLT before
    congr 1
    exact propext (rank_lt prices)

noncomputable def rankRows (prices : Fin n → D) (adj : Fin n → List (Fin n)) (i : Nat) : List Nat :=
  if h : i < n then (adj ((order prices).symm ⟨i,h⟩)).map (number prices) else []

theorem rankRows_at (prices : Fin n → D) (adj : Fin n → List (Fin n)) (x : Fin n) :
    rankRows prices adj (number prices x) = (adj x).map (number prices) := by
  have hinv : (order prices).symm ⟨number prices x, number_bound prices x⟩ = x :=
    (order prices).symm_apply_apply x
  simp only [rankRows, dite_eq_left (number_bound prices x), hinv]

theorem rankRows_symmetric (prices : Fin n → D) (adj : Fin n → List (Fin n))
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) : SymmetricRows (rankRows prices adj) := by
  intro i j h
  by_cases hi : i < n
  · let x := (order prices).symm ⟨i,hi⟩
    have ix : number prices x = i := congrArg Fin.val ((order prices).apply_symm_apply ⟨i,hi⟩)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (by simpa [rankRows, hi, x] using h)
    rw [rankRows_at, ← ix]
    exact List.mem_map.mpr ⟨x,symm x y hy,rfl⟩
  · simp [rankRows, hi] at h

def run (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat) (seeds : List (Fin n)) :
    Comparison.Answer (Fin n) :=
  let forest := GroupingFIFO.forest (before prices) adj d seeds
  let blocks := forest.flatMap (Comparison.Tree.blocks none none)
  ⟨forest.flatMap Comparison.Tree.pivots,
    blocks.map (Comparison.finishBlock (before prices) adj seeds blocks)⟩

theorem run_eq (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) : run prices adj d seeds = Comparison.run (before prices) adj d seeds := by
  simp only [run, GroupingFIFO.forest_eq, Comparison.run]

def runIndexed (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) : Comparison.Answer (Fin n) :=
  let forest := (IndexedGroupingGrowth.run (before prices) adj d seeds).forest
  let blocks := forest.flatMap (Comparison.Tree.blocks none none)
  ⟨forest.flatMap Comparison.Tree.pivots, IndexedGroupingFinish.finish (before prices) adj blocks⟩

theorem run_transport (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) :
    Comparison.run Refinement.natLT (rankRows prices adj) d (seeds.map (number prices)) =
      (run prices adj d seeds).rename (number prices) :=
  by
    rw [run_eq]
    exact Comparison.run_rename (embedding prices) (rankRows_at prices adj) d seeds

noncomputable def certificate (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (hd : 0 < d) (symm : ∀ x y, y ∈ adj x → x ∈ adj y)
    (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    Cover d n (rankRows prices adj) (seeds.map (number prices)) :=
  terminalCover hd _ (rankRows_symmetric prices adj symm) _ (distinct.map (number_injective prices))
    (fun i hi => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      exact number_bound prices x)

private theorem indexed_forest (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    (IndexedGroupingGrowth.run (before prices) adj d seeds).forest =
      Comparison.regions (before prices) adj d seeds.length seeds := by
  have order : ∀ x y, before prices x y = decide (number prices x < number prices y) :=
    fun x y => ((embedding prices).compares x y).symm
  rw [IndexedGroupingGrowth.forest_eq order (number_injective prices) adj d seeds distinct,GroupingFIFO.forest_eq]

theorem indexed_partition (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (hd : 0 < d) (symm : ∀ x y, y ∈ adj x → x ∈ adj y) (seeds : List (Fin n))
    (distinct : seeds.Nodup) :
    let forest := (IndexedGroupingGrowth.run (before prices) adj d seeds).forest
    ((forest.flatMap (Comparison.Tree.blocks none none)).flatMap Comparison.Block.members).Perm seeds := by
  let rank := number prices
  let namedRows := rankRows prices adj
  let rankedSeeds := seeds.map rank
  let blocks := (Comparison.regions (before prices) adj d seeds.length seeds).flatMap
    (Comparison.Tree.blocks none none)
  let rankedBlocks :=
    (Comparison.regions Refinement.natLT namedRows d rankedSeeds.length rankedSeeds).flatMap
      (Comparison.Tree.blocks none none)
  let c := certificate prices adj d hd symm seeds distinct
  have renamed : rankedBlocks = blocks.map (Comparison.Block.rename rank) :=
    Comparison.blocks_rename (embedding prices) (rankRows_at prices adj) d seeds
  have bounded : ∀ z ∈ rankedSeeds, z < n := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact number_bound prices x
  have same : rankedBlocks.map (Refinement.readBlock n) = c.blocks :=
    (Refinement.forest_same hd namedRows (rankRows_symmetric prices adj symm) rankedSeeds.length
      rankedSeeds (distinct.map (number_injective prices)) bounded (Nat.le_refl _)).2
  have all := c.partition
  rw [← same,renamed] at all
  simp only [List.flatMap_map,Refinement.readBlock,Comparison.Block.rename] at all
  rw [← List.map_flatMap] at all
  dsimp only
  rw [indexed_forest prices adj d seeds distinct]
  exact (List.map_perm_map_iff (number_injective prices)).mp all

theorem runIndexed_eq (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (hd : 0 < d) (symm : ∀ x y, y ∈ adj x → x ∈ adj y) (seeds : List (Fin n))
    (distinct : seeds.Nodup) : runIndexed prices adj d seeds = Comparison.run (before prices) adj d seeds := by
  let forest := (IndexedGroupingGrowth.run (before prices) adj d seeds).forest
  let blocks := forest.flatMap (Comparison.Tree.blocks none none)
  have partition := indexed_partition prices adj d hd symm seeds distinct
  have nodup := partition.nodup_iff.mpr distinct
  have finish := IndexedGroupingFinish.finish_eq (before prices) adj seeds blocks nodup partition
  unfold runIndexed Comparison.run
  change Comparison.Answer.mk (forest.flatMap Comparison.Tree.pivots)
    (IndexedGroupingFinish.finish (before prices) adj blocks) = _
  rw [finish]
  dsimp only [blocks,forest]
  rw [indexed_forest prices adj d seeds distinct]

theorem run_certificate (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (hd : 0 < d) (symm : ∀ x y, y ∈ adj x → x ∈ adj y)
    (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    let cert := certificate prices adj d hd symm seeds distinct
    let answer := (run prices adj d seeds).rename (number prices)
    answer.purchases = cert.pivots ∧ ∃ bs : List (Comparison.Block Nat),
      bs.map (Refinement.readBlock n) = cert.blocks ∧
      answer.blocks = bs.map (Comparison.finishBlock Refinement.natLT
        (rankRows prices adj) (seeds.map (number prices)) bs) ∧
      ∀ b ∈ bs,
        let out := Comparison.finishBlock Refinement.natLT
          (rankRows prices adj) (seeds.map (number prices)) bs b
        (out.map Prod.fst).Perm b.members ∧ ∀ z o, (z,o) ∈ out → o = cert.closer z := by
  have compare := Refinement.run_same (n := n) hd (rankRows prices adj)
    (rankRows_symmetric prices adj symm) (seeds.map (number prices))
    (distinct.map (number_injective prices)) (fun i hi => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
      exact number_bound prices x)
  dsimp only at compare ⊢
  rw [run_transport] at compare
  exact compare

theorem purchase_bound (prices : Fin n → D) (adj : Fin n → List (Fin n)) (d : Nat)
    (hd : 0 < d) (symm : ∀ x y, y ∈ adj x → x ∈ adj y)
    (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    (run prices adj d seeds).purchases.length ≤ 2 * (seeds.length / (2*d)) := by
  have h := (certificate prices adj d hd symm seeds distinct).purchase_bound hd
  rw [← (run_certificate prices adj d hd symm seeds distinct).1] at h
  simpa [Comparison.Answer.rename] using h

omit [LinearOrder D] in
/-- Construct the neighbor rows used by grouping, retaining incidence multiplicity. -/
def selectedNeighbors (es : OriginalRows.Input n m D) (keep : Vector Bool m) :
    Fin n → List (Fin n) :=
  let rows := OriginalRows.select (OriginalRows.build es) keep
  fun x => (rows.get x).map Prod.fst

omit [LinearOrder D] in
theorem selectedNeighbors_iff (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (x y : Fin n) :
    y ∈ selectedNeighbors es keep x ↔
      ∃ id, OriginalOutput.Incident (OriginalRows.graph es) id x (es.get id).weight y ∧
        keep.get id = true := by
  constructor
  · intro hy
    obtain ⟨⟨z,id⟩, hm, rfl⟩ := List.mem_map.mp hy
    exact ⟨id, (OriginalRows.selected_incidence es keep x z id).mp hm⟩
  · rintro ⟨id, hi, hk⟩
    exact List.mem_map.mpr ⟨(y,id), (OriginalRows.selected_incidence es keep x y id).mpr ⟨hi,hk⟩, rfl⟩

omit [LinearOrder D] in
theorem selectedNeighbors_symm (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (x y : Fin n) (h : y ∈ selectedNeighbors es keep x) :
    x ∈ selectedNeighbors es keep y := by
  obtain ⟨id,edge,kept⟩ := (selectedNeighbors_iff es keep x y).mp h
  exact (selectedNeighbors_iff es keep y x).mpr ⟨id,edge.reverse,kept⟩

omit [LinearOrder D] in
theorem selectedNeighbors_mass (es : OriginalRows.Input n m D) (keep : Vector Bool m) :
    (∑ x : Fin n, (selectedNeighbors es keep x).length) ≤ 2*m := by
  simpa only [selectedNeighbors, List.length_map] using OriginalRows.selected_mass es keep

omit [LinearOrder D] in
theorem selected_seed_mass (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    Comparison.rowMass (selectedNeighbors es keep) seeds ≤ 2*m := by
  let row := fun x => (selectedNeighbors es keep x).length
  have unfoldRows (xs : List (Fin n)) :
      Comparison.rowMass (selectedNeighbors es keep) xs = (xs.map row).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change row x + Comparison.rowMass (selectedNeighbors es keep) xs = row x + (xs.map row).sum
      rw [ih]
  rw [unfoldRows, ← List.sum_toFinset _ distinct]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans
    (selectedNeighbors_mass es keep)

theorem selected_growth_counts (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (prices : Fin n → D) (d : Nat) (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    let growth := IndexedGroupingGrowth.run (before prices) (selectedNeighbors es keep) d seeds
    growth.pops ≤ 2*m ∧ growth.reads ≤ 6*m ∧ growth.comparisons ≤ 4*m := by
  intro growth
  have costs := IndexedGroupingGrowth.run_counts (before prices) (selectedNeighbors es keep) d seeds
  have mass := selected_seed_mass es keep seeds distinct
  change growth.pops+growth.fuel ≤ Comparison.rowMass (selectedNeighbors es keep) seeds ∧
    growth.reads ≤ 3*growth.pops ∧ growth.comparisons ≤ 2*growth.pops at costs
  omega

theorem selected_split_counts (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (prices : Fin n → D) (d : Nat) (hd : 0 < d) (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    let growth := IndexedGroupingGrowth.run (before prices) (selectedNeighbors es keep) d seeds
    growth.splitWrites ≤ 2*seeds.length ∧ growth.state.nodes.size ≤ 3*seeds.length := by
  let adj := selectedNeighbors es keep
  let symm := selectedNeighbors_symm es keep
  let c := certificate prices adj d hd symm seeds distinct
  have compare : ∀ x y, before prices x y = decide (number prices x < number prices y) :=
    fun x y => ((embedding prices).compares x y).symm
  have results : runIndexed prices adj d seeds = run prices adj d seeds :=
    (runIndexed_eq prices adj d hd symm seeds distinct).trans (run_eq prices adj d seeds).symm
  have chosen : ((run prices adj d seeds).rename (number prices)).purchases = c.pivots :=
    (run_certificate prices adj d hd symm seeds distinct).1
  have equal := congrArg List.length chosen
  simp only [Comparison.Answer.rename,List.length_map] at equal
  have same :
      ((IndexedGroupingGrowth.run (before prices) adj d seeds).forest.flatMap Comparison.Tree.pivots).length =
        c.pivots.length :=
    (congrArg (fun a : Comparison.Answer (Fin n) => a.purchases.length) results).trans equal
  have result := IndexedGroupingGrowth.cover_cost compare (number_injective prices) adj d hd seeds distinct c same
  simpa only [List.length_map,show seeds.length+2*seeds.length = 3*seeds.length by omega] using result

private theorem block_count (t : Comparison.Tree (Fin n)) (lo hi : Option (Fin n)) :
    (t.blocks lo hi).length = 1+t.pivots.length := by
  induction t generalizing lo hi with
  | leaf _ => rfl
  | fork p l r il ir =>
    simp only [Comparison.Tree.blocks,Comparison.Tree.pivots,List.length_cons,List.length_append,il,ir]
    omega

private theorem forest_block_count (ts : List (Comparison.Tree (Fin n))) :
    (ts.flatMap (Comparison.Tree.blocks none none)).length =
      ts.length+(ts.flatMap Comparison.Tree.pivots).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_cons,List.length_append,block_count]
    omega

theorem selected_finish_counts (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (prices : Fin n → D) (d : Nat) (hd : 0 < d) (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    let adj := selectedNeighbors es keep
    let growth := IndexedGroupingGrowth.run (before prices) adj d seeds
    let blocks := growth.forest.flatMap (Comparison.Tree.blocks none none)
    IndexedGroupingFinish.finishScanCharge (before prices) adj blocks ≤ n+8*seeds.length+6*m := by
  intro adj growth blocks
  have order : ∀ x y, before prices x y = decide (number prices x < number prices y) :=
    fun x y => ((embedding prices).compares x y).symm
  have partition := indexed_partition prices adj d hd (selectedNeighbors_symm es keep) seeds distinct
  change (blocks.flatMap Comparison.Block.members).Perm seeds at partition
  have charges := IndexedGroupingFinish.finishScanCharge_le (before prices) adj seeds blocks partition
  have mass : Comparison.rowMass adj seeds ≤ 2*m := selected_seed_mass es keep seeds distinct
  have split := IndexedGroupingGrowth.split_count order (number_injective prices) adj d seeds distinct
  change growth.splits = (growth.forest.flatMap Comparison.Tree.pivots).length at split
  have nodes := (IndexedGroupingGrowth.run_allocation (before prices) adj d seeds).1
  change growth.state.nodes.size = growth.roots.length+2*growth.splits at nodes
  have roots : growth.forest.length ≤ growth.roots.length := List.length_filterMap_le _ _
  have leaves := forest_block_count growth.forest
  change blocks.length = _ at leaves
  have allocated := (selected_split_counts es keep prices d hd seeds distinct).2
  change growth.state.nodes.size ≤ 3*seeds.length at allocated
  omega

theorem selected_purchase_bound (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (prices : Fin n → D) (d : Nat) (hd : 0 < d) (seeds : List (Fin n)) (distinct : seeds.Nodup) :
    (run prices (selectedNeighbors es keep) d seeds).purchases.length ≤ 2 * (seeds.length / (2*d)) :=
  purchase_bound prices _ d hd (selectedNeighbors_symm es keep) seeds distinct

def rankPairs (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (prices : Fin n → D) : List Incidence :=
  ((List.finRange m).filter keep.get).map fun id =>
    (number prices (es.get id).left, number prices (es.get id).right)

theorem selected_rank_row (es : OriginalRows.Input n m D) (keep : Vector Bool m)
    (prices : Fin n → D) (x : Fin n) :
    ((selectedNeighbors es keep x).map (number prices)) =
      adjacency (rankPairs es keep prices) (number prices x) := by
  unfold selectedNeighbors
  rw [OriginalRows.select_get, OriginalRows.build_get, OriginalRows.ordered_row]
  simp only [OriginalRows.darts, List.filter_map, List.filter_filter, List.map_map,
    List.filter_flatMap, List.map_flatMap, Function.comp_apply, OriginalRows.destination, rankPairs]
  induction List.finRange m with
  | nil => rfl
  | cons i is ih =>
    have eq (y : Fin n) : number prices y = number prices x ↔ y = x :=
      ⟨fun h => number_injective prices h,congrArg (number prices)⟩
    have rev (y : Fin n) : number prices x = number prices y ↔ y = x := eq_comm.trans (eq y)
    rw [List.flatMap_cons, ih]
    cases hi : keep.get i <;>
      by_cases hl : (es.get i).left = x <;> by_cases hr : (es.get i).right = x <;>
      simp [hi, hl, hr, adjacency, rev, OriginalRows.destination, Function.comp_def,
        TruncatedPrim.head, TruncatedPrim.tail, OriginalRows.numbered]

theorem number_le (prices : Fin n → D) {x y : Fin n}
    (h : number prices x ≤ number prices y) : prices x ≤ prices y := by
  rcases Nat.lt_or_eq_of_le h with less | eq
  · have hkey : key prices x < key prices y := (rank_lt prices).mp less
    rcases Prod.Lex.lt_iff.mp hkey with h | ⟨h,_⟩
    · exact le_of_lt h
    · exact le_of_eq h
  · exact le_of_eq (congrArg prices (number_injective prices eq))

open scoped NNReal

private noncomputable def priceAt (prices : Fin n → ℝ≥0) (i : Nat) : ℝ≥0 :=
  if hi : i < n then prices ((order prices).symm ⟨i,hi⟩) else 0

private noncomputable def rankId (prices : Fin n → ℝ≥0) (i : Nat) : Nat :=
  if hi : i < n then ((order prices).symm ⟨i,hi⟩).val else 0

private theorem rank_enumerates (prices : Fin n → ℝ≥0) :
    ((List.finRange n).map (number prices)).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange n).map (number_injective prices)) List.nodup_range).mpr
  intro i
  rw [List.mem_range]
  constructor
  · rintro hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact number_bound prices x
  · intro hi
    let x := (order prices).symm ⟨i,hi⟩
    exact List.mem_map.mpr ⟨x,List.mem_finRange x,
      congrArg Fin.val ((order prices).apply_symm_apply ⟨i,hi⟩)⟩

/-- Interpret the original real-weight instance in the rank vocabulary of the
declarative hardening proof. The comparison program need not construct ranks. -/
noncomputable def hardeningInput (es : OriginalRows.Input n m ℝ≥0) (prices : Fin n → ℝ≥0)
    (k d : Nat) (hd : 0 < d) (G A M H₀ : ℝ) : RealGroupingGuard.Input where
  n := n
  k := k
  d := d
  positiveHalf := hd
  order := (List.finRange n).map (number prices)
  enumerates := rank_enumerates prices
  edges := List.ofFn fun id =>
    ⟨number prices (es.get id).left, number prices (es.get id).right, (es.get id).weight⟩
  valid e he := by
    obtain ⟨id, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨number_bound prices _, number_bound prices _⟩
  oldPrice := priceAt prices
  G := G
  A := A
  M := M
  H₀ := H₀

theorem number_surjective_below (prices : Fin n → ℝ≥0) {i : Nat} (hi : i < n) :
    ∃ x, number prices x = i :=
  ⟨(order prices).symm ⟨i,hi⟩, congrArg Fin.val ((order prices).apply_symm_apply ⟨i,hi⟩)⟩

theorem oldPrice_number (es : OriginalRows.Input n m ℝ≥0) (prices : Fin n → ℝ≥0)
    (k d : Nat) (hd : 0 < d) (G A M H₀ : ℝ) (x : Fin n) :
    (hardeningInput es prices k d hd G A M H₀).oldPrice (number prices x) = prices x := by
  change priceAt prices (number prices x) = prices x
  rw [priceAt, dite_eq_left (number_bound prices x)]
  exact congrArg prices ((order prices).symm_apply_apply x)

theorem physical_number (es : OriginalRows.Input n m ℝ≥0) (prices : Fin n → ℝ≥0)
    (k d : Nat) (hd : 0 < d) (G A M H₀ : ℝ) (x y : Fin n) (w : ℝ≥0) :
    RealGroupingGuard.Physical (hardeningInput es prices k d hd G A M H₀).edges
      (number prices x) w (number prices y) ↔
    ∃ id, OriginalOutput.Incident (OriginalRows.graph es) id x w y := by
  constructor
  · rintro ⟨e,he,hw,ends⟩
    obtain ⟨id,rfl⟩ := List.mem_ofFn.mp he
    exact ⟨id,es.get id,rfl,hw,ends.imp
      (fun ⟨l,r⟩ => ⟨number_injective prices l,number_injective prices r⟩)
      (fun ⟨l,r⟩ => ⟨number_injective prices l,number_injective prices r⟩)⟩
  · rintro ⟨id,e,he,hw,ends⟩
    cases Option.some.inj he
    exact ⟨_,List.mem_ofFn.mpr ⟨id,rfl⟩,hw,ends.imp
      (fun ⟨l,r⟩ => ⟨congrArg (number prices) l,congrArg (number prices) r⟩)
      (fun ⟨l,r⟩ => ⟨congrArg (number prices) l,congrArg (number prices) r⟩)⟩

theorem hardening_stable (es : OriginalRows.Input n m ℝ≥0) (prices : Fin n → ℝ≥0)
    (k d : Nat) (hd : 0 < d) (G A M H₀ : ℝ) :
    (hardeningInput es prices k d hd G A M H₀).StableOrder (rankId prices) := by
  intro a ha b hb
  change a < n at ha
  change b < n at hb
  let x := (order prices).symm ⟨a,ha⟩
  let y := (order prices).symm ⟨b,hb⟩
  have ax : number prices x = a := congrArg Fin.val ((order prices).apply_symm_apply ⟨a,ha⟩)
  have by' : number prices y = b := congrArg Fin.val ((order prices).apply_symm_apply ⟨b,hb⟩)
  change a < b ↔ priceAt prices a < priceAt prices b ∨
    priceAt prices a = priceAt prices b ∧ rankId prices a < rankId prices b
  simp only [priceAt, rankId, dite_eq_left ha, dite_eq_left hb]
  change a < b ↔ prices x < prices y ∨ prices x = prices y ∧ x.val < y.val
  rw [← ax, ← by']
  exact (rank_lt prices).trans Prod.Lex.lt_iff

end UndirectedSSSP.NativeGrouping
