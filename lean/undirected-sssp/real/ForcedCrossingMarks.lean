import HardeningPipeline
import Mathlib.Tactic.FinCases

/-! Native marking and body indices for the seven-vertex crossing fixture. -/

namespace UndirectedSSSP.ForcedCrossingMarks

open scoped NNReal
open Hardening (Walk)

abbrev Vertex := Fin 7
abbrev EdgeId := Fin 6

def fixture : TreeMarks.Forest Vertex :=
  .node 0 (.node 1 (.node 2 (.node 3 (.node 4 .nil (.node 5 .nil (.node 6 .nil .nil))) .nil) .nil) .nil) .nil

def markBits : Vector Bool 7 :=
  ⟨#[true,false,false,true,false,false,false], rfl⟩

/-- The native threshold marks the three-leaf hub; source insertion marks zero. -/
theorem select_marks :
    (AutomaticMarkedMST.select fixture 0 4 (by decide)).bits = markBits := by decide

def left : EdgeId → Vertex :=
  (⟨#[0,1,2,3,3,3], rfl⟩ : Vector Vertex 6).get

def right : EdgeId → Vertex :=
  (⟨#[1,2,3,4,5,6], rfl⟩ : Vector Vertex 6).get

def weight (W : ℝ≥0) (i : EdgeId) : ℝ≥0 :=
  if i = 1 then W else 1

def original (W : ℝ≥0) : OriginalMarks.Original 7 6 :=
  fun i => ⟨left i, weight W i, right i⟩

def nativeEdges (W : ℝ≥0) : NativeHardening.Edges 7 6 :=
  HardeningPipeline.edges (original W)

@[simp] theorem nativeEdges_get (W : ℝ≥0) (i : EdgeId) :
    (nativeEdges W).get i = ⟨left i, right i, weight W i⟩ :=
  HardeningPipeline.edges_get (original W) i

def mark (v : Vertex) : Bool := markBits.get v
def level (v : Vertex) : Nat := if v = 0 ∨ v = 3 then 0 else 1
noncomputable def price (v : Vertex) : ℝ≥0 := level v

theorem mark_iff (v : Vertex) : mark v = true ↔ v = 0 ∨ v = 3 := by
  fin_cases v <;> decide

private theorem unitLower (W : ℝ≥0) (long : 1 ≤ W) (i : EdgeId) : 1 ≤ weight W i := by
  unfold weight
  split <;> first | exact long | exact le_rfl

private theorem arcLower (W : ℝ≥0) (long : 1 ≤ W) {x y : Vertex} {w : ℝ≥0}
    (e : OriginalMarks.Arc (original W) x w y) : 1 ≤ w := by
  obtain ⟨i, h, _⟩ := e
  rw [← h]
  exact unitLower W long i

private theorem one_step (W : ℝ≥0) {x y : Vertex} {i : EdgeId}
    (w : weight W i = 1) (ends : (left i = x ∧ right i = y) ∨ (right i = x ∧ left i = y)) :
    Walk (OriginalMarks.Arc (original W)) x y 1 := by
  have e : OriginalMarks.Arc (original W) x 1 y := ⟨i,w,ends⟩
  simpa only [zero_add] using Walk.snoc Walk.nil e

private theorem reached (W : ℝ≥0) (v : Vertex) :
    ∃ q, mark q = true ∧ Walk (OriginalMarks.Arc (original W)) v q (price v) := by
  fin_cases v
  · exact ⟨0,rfl,.nil⟩
  · exact ⟨0,rfl,one_step W (i := 0) (by simp [weight]) (Or.inr ⟨rfl,rfl⟩)⟩
  · exact ⟨3,rfl,one_step W (i := 2) (by simp [weight]) (Or.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨3,rfl,.nil⟩
  · exact ⟨3,rfl,one_step W (i := 3) (by simp [weight]) (Or.inr ⟨rfl,rfl⟩)⟩
  · exact ⟨3,rfl,one_step W (i := 4) (by simp [weight]) (Or.inr ⟨rfl,rfl⟩)⟩
  · exact ⟨3,rfl,one_step W (i := 5) (by simp [weight]) (Or.inr ⟨rfl,rfl⟩)⟩

/-- The old nearest-mark labels are attained and minimal on the physical
original edge IDs. -/
theorem nearest (W : ℝ≥0) (long : 1 ≤ W) (v : Vertex) :
    OriginalMarks.Nearest (original W) mark v (price v) := by
  refine ⟨reached W v,?_⟩
  intro q w marked walk
  by_cases own : v = 0 ∨ v = 3
  · simp [price,level,own]
  · have label : price v = 1 := by simp [price,level,own]
    rw [label]
    cases walk with
    | nil => exact (own ((mark_iff _).mp marked)).elim
    | snoc before edge =>
      exact (arcLower W long edge).trans (le_add_of_nonneg_left zero_le)

private theorem candidate_off (W G : ℝ≥0) (bridge : 4*G < W) (i : EdgeId) :
    NativeHardening.candidate 0 (fun q => 4*G*q) (price (left i)) (weight W i) (price (right i)) = false := by
  simp only [NativeHardening.candidate, decide_eq_false_iff_not]
  fin_cases i
  · exact fun h => (lt_irrefl (0 : ℝ≥0)) h.1
  · intro h
    have bound : W ≤ 4*G*max 1 1 := h.2.2
    exact (not_le.mpr bridge) (by simpa using bound)
  · exact fun h => (lt_irrefl (0 : ℝ≥0)) h.2.1
  · exact fun h => (lt_irrefl (0 : ℝ≥0)) h.1
  · exact fun h => (lt_irrefl (0 : ℝ≥0)) h.1
  · exact fun h => (lt_irrefl (0 : ℝ≥0)) h.1

private theorem near_clear (W G A : ℝ≥0) (bridge : 4*G < W) :
    NativeHardening.nearPairs (nativeEdges W) price G A = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro pair hit
  obtain ⟨i,l,r,passes⟩ := (NativeHardening.pairs_mem (nativeEdges W)
    (NativeHardening.near 0 (fun q => 4*G*q) (fun q => A*q)) price pair.1 pair.2).mp hit
  rw [← l, ← r, nativeEdges_get, NativeHardening.near, candidate_off W G bridge] at passes
  contradiction

private theorem empty_path {n : Nat} {x y : Fin n}
    (p : Bottleneck.Path (ThresholdComponents.arc ([] : List (Fin n × Fin n))) x y) : x = y := by
  cases p with
  | nil => rfl
  | cons edge _ => simp [ThresholdComponents.arc] at edge

private theorem labels_unique {n : Nat} :
    Function.Injective (ExecutableFrontend.componentLabels ([] : List (Fin n × Fin n))).get := by
  intro x y eq
  exact empty_path ((ExecutableFrontend.componentLabels_iff [] x y).mp eq)

private theorem near_distinct (W G A : ℝ≥0) (bridge : 4*G < W) :
    Function.Injective (NativeHardening.nearLabels (nativeEdges W) price G A).get := by
  change Function.Injective
    (ExecutableFrontend.componentLabels (NativeHardening.nearPairs (nativeEdges W) price G A)).get
  rw [near_clear W G A bridge]
  exact labels_unique

private theorem near_size_one (W G A : ℝ≥0) (bridge : 4*G < W) (v : Vertex) :
    let labels := NativeHardening.nearLabels (nativeEdges W) price G A
    (NativeHardening.sizeTable labels).get (labels.get v) = 1 := by
  dsimp only
  rw [NativeHardening.sizeTable_get, List.count_map_of_injective _ _ (near_distinct W G A bridge),
    List.count_finRange]

theorem keep_clear (W G A : ℝ≥0) (bridge : 4*G < W) :
    NativeHardening.mask (nativeEdges W) price 4 G A = Vector.replicate 6 false := by
  ext i hi
  let id : EdgeId := ⟨i,hi⟩
  change (NativeHardening.mask (nativeEdges W) price 4 G A).get id = _
  rw [NativeHardening.mask, NativeHardening.candidateMask_get, nativeEdges_get, candidate_off W G bridge]
  simp

private def liveSites : List Vertex := [1,2,4,5,6]

private theorem actual_seeds (W G A : ℝ≥0) (bridge : 4*G < W) :
    let labels := NativeHardening.nearLabels (nativeEdges W) price G A
    (List.finRange 7).filter (NativeHardening.isLive 0 price labels (NativeHardening.sizeTable labels) 4) =
      liveSites := by
  dsimp only
  have live v := near_size_one W G A bridge v
  have simplify (v : Vertex) : NativeHardening.isLive 0 price
      (NativeHardening.nearLabels (nativeEdges W) price G A)
      (NativeHardening.sizeTable (NativeHardening.nearLabels (nativeEdges W) price G A)) 4 v =
      !mark v := by
    apply Bool.eq_iff_iff.mpr
    simp only [NativeHardening.isLive, decide_eq_true_eq, live, Bool.not_eq_true']
    fin_cases v <;> simp [mark, markBits, price, level, Vector.get]
  rw [List.filter_congr (fun x _ => simplify x)]
  decide

private theorem no_neighbors (W G A : ℝ≥0) (bridge : 4*G < W) :
    NativeGrouping.selectedNeighbors (nativeEdges W) (NativeHardening.mask (nativeEdges W) price 4 G A) =
      fun _ => [] := by
  funext x
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y found
  obtain ⟨i,_,kept⟩ := (NativeGrouping.selectedNeighbors_iff ..).mp found
  rw [keep_clear W G A bridge] at kept
  rw [show (Vector.replicate 6 false).get i = false from Vector.getElem_replicate i.isLt] at kept
  cases kept

private theorem same_compare : NativeGrouping.before price = NativeGrouping.before level := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [NativeGrouping.before_eq_true, price, Nat.cast_lt, Nat.cast_inj]

open SSSP.OrderedGrouping

private def result : Comparison.Answer Vertex :=
  NativeGrouping.runIndexed level (fun _ => []) 2 liveSites

private theorem answer_eq (W G A : ℝ≥0) (bridge : 4*G < W) :
    (NativeHardening.prepareReal (nativeEdges W) price 4 2 G A).answer = result := by
  rw [(NativeHardening.prepare_real_outputs (nativeEdges W) price 4 2 G A).2.2]
  let labels := NativeHardening.nearLabels (nativeEdges W) price G A
  change NativeGrouping.runIndexed price
    (NativeGrouping.selectedNeighbors (nativeEdges W) (NativeHardening.mask (nativeEdges W) price 4 G A))
    2 ((List.finRange 7).filter (NativeHardening.isLive 0 price labels (NativeHardening.sizeTable labels) 4)) = _
  rw [no_neighbors W G A bridge, actual_seeds W G A bridge]
  unfold result NativeGrouping.runIndexed
  rw [same_compare]

private theorem no_purchase : result.purchases = [] := by decide

def tags : GroupingTags.Slots 7 :=
  ⟨#[none,some (0,none),some (1,none),none,some (2,none),some (3,none),some (4,none)],rfl⟩

private theorem result_blocks :
    result.blocks = [[(1,none)],[(2,none)],[(4,none)],[(5,none)],[(6,none)]] := by
  unfold result
  rw [NativeGrouping.runIndexed_eq level (fun _ => []) 2 (by decide) (by simp) liveSites (by decide)]
  simp [Comparison.run, liveSites, Comparison.regions, Comparison.drain, Comparison.rowMass,
    Comparison.Tree.blocks, Comparison.finishBlock, Comparison.proposal, Comparison.least?,
    Comparison.ordered, Comparison.sweep]

private theorem singleton_tags : GroupingTags.build result = tags := by
  unfold GroupingTags.build
  rw [result_blocks]
  decide

noncomputable def prepared (W G A multiplier : ℝ≥0) : HardMarks.Prepared 7 6 :=
  HardMarks.prepareReal (nativeEdges W) price 4 2 G A multiplier markBits

/-- All five positive sites are active singleton bags in the actual grouping. -/
theorem actual_tags (W G A multiplier : ℝ≥0) (bridge : 4*G < W) :
    (prepared W G A multiplier).tags = tags := by
  change GroupingTags.build (NativeHardening.prepareReal (nativeEdges W) price 4 2 G A).answer = _
  rw [answer_eq W G A bridge, singleton_tags]

private theorem actual_keep (W G A multiplier : ℝ≥0) (bridge : 4*G < W) :
    (prepared W G A multiplier).keep = Vector.replicate 6 false :=
  keep_clear W G A bridge

private theorem no_guards (W G A multiplier : ℝ≥0) (bridge : 4*G < W) :
    (prepared W G A multiplier).guards = [] := by
  change HardMarks.guards (nativeEdges W) price (NativeHardening.mask (nativeEdges W) price 4 G A)
    (prepared W G A multiplier).tags = _
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g present
  have h := (HardMarks.guard_mem (nativeEdges W) price _ (prepared W G A multiplier).tags g).mp present
  rw [no_neighbors W G A bridge] at h
  exact List.not_mem_nil h.1

/-- Native hardening leaves precisely the source and the hub hard. -/
theorem actual_hard (W G A multiplier : ℝ≥0) (bridge : 4*G < W) :
    (prepared W G A multiplier).hard = markBits := by
  ext i hi
  let v : Vertex := ⟨i,hi⟩
  let labels := NativeHardening.nearLabels (nativeEdges W) price G A
  let answer := (NativeHardening.prepareReal (nativeEdges W) price 4 2 G A).answer
  change (HardMarks.close labels
    (HardMarks.seeds (fun r => multiplier*r) price labels 4 markBits answer.purchases
      (prepared W G A multiplier).guards)).get v = markBits.get v
  have purchases : answer.purchases = [] := by
    dsimp only [answer]
    rw [answer_eq W G A bridge]
    exact no_purchase
  rw [purchases, no_guards W G A multiplier bridge]
  let seed := HardMarks.seeds (fun r => multiplier*r) price labels 4 markBits [] []
  have seed_spec (x : Vertex) : seed.get x = true ↔ markBits.get x = true := by
    rw [HardMarks.seeds_get, near_size_one W G A bridge x]
    simp
  apply Bool.eq_iff_iff.mpr
  rw [HardMarks.close_get]
  constructor
  · rintro ⟨x,same,on⟩
    have eq := near_distinct W G A bridge same
    exact eq ▸ (seed_spec x).mp on
  · intro marked
    exact ⟨v,rfl,(seed_spec v).mpr marked⟩

noncomputable def bodyLabels (W G A multiplier : ℝ≥0) : Vector Vertex 7 :=
  let p := prepared W G A multiplier
  NativeBodies.labels (nativeEdges W) p.keep p.hard p.tags

private noncomputable def bodySlots (W G A multiplier : ℝ≥0) : Vector (Option Vertex) 7 :=
  let p := prepared W G A multiplier
  NativeBodies.sparse (bodyLabels W G A multiplier) p.hard p.tags

noncomputable def bodies (W G A multiplier : ℝ≥0) :
    NativeBodies.Dense (bodySlots W G A multiplier) :=
  NativeBodies.dense _

private theorem no_pairs (W G A multiplier : ℝ≥0) (bridge : 4*G < W) :
    let p := prepared W G A multiplier
    NativeBodies.pairs (nativeEdges W) p.keep p.hard p.tags = [] := by
  dsimp only
  rw [NativeBodies.pairs, actual_keep W G A multiplier bridge]
  apply List.filterMap_eq_nil_iff.mpr
  intro i _
  rw [show (Vector.replicate 6 false).get i = false from Vector.getElem_replicate i.isLt]
  rfl

private theorem all_labels_distinct (W G A multiplier : ℝ≥0) (bridge : 4*G < W) :
    Function.Injective (bodyLabels W G A multiplier).get := by
  unfold bodyLabels NativeBodies.labels
  dsimp only
  rw [no_pairs W G A multiplier bridge]
  exact labels_unique

private theorem slots_soft (W G A multiplier : ℝ≥0) (bridge : 4*G < W)
    (v : Vertex) (soft : mark v = false) :
    (bodySlots W G A multiplier).get v = some ((bodyLabels W G A multiplier).get v) := by
  unfold bodySlots
  apply (NativeBodies.sparse_read _ _ _ _ _).mpr
  refine ⟨?_,rfl⟩
  rw [NativeBodies.active, actual_hard W G A multiplier bridge, actual_tags W G A multiplier bridge]
  fin_cases v <;> first | contradiction | decide

/-- The two bridge endpoints are both soft and their actual native owner
indices are different. -/
theorem crossing_owners (W G A multiplier : ℝ≥0) (bridge : 4*G < W) :
    ∃ i j : Fin (bodies W G A multiplier).size,
      (bodies W G A multiplier).owner.get 1 = some i ∧
        (bodies W G A multiplier).owner.get 2 = some j ∧ i ≠ j := by
  let dense := bodies W G A multiplier
  have left := slots_soft W G A multiplier bridge 1 rfl
  have right := slots_soft W G A multiplier bridge 2 rfl
  obtain ⟨i,hi,_⟩ := (dense.maps 1 _).mp left
  obtain ⟨j,hj,_⟩ := (dense.maps 2 _).mp right
  refine ⟨i,j,hi,hj,?_⟩
  rintro rfl
  have same := (dense.owner_eq_iff hi).mp hj
  rw [left,right,Option.some.injEq] at same
  exact (show (1:Vertex) ≠ 2 by decide) (all_labels_distinct W G A multiplier bridge same)

end UndirectedSSSP.ForcedCrossingMarks
