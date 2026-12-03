import NativeGrouping
import ExecutableFrontend

/-! Candidate selection and the first near-component pass. The input edge
vector supplies the IDs for both the grouping rows and the union stream. -/

namespace UndirectedSSSP.NativeHardening

open scoped NNReal
open RealGroupingGuard (Candidate Near Connected)

variable {n m : Nat}

abbrev Edges (n m : Nat) := OriginalRows.Input n m ℝ≥0

/-- The three threshold comparisons for a candidate incidence, with its
fixed multiplier supplied as an addition circuit. -/
def candidate {D : Type*} [LinearOrder D] (zero : D) (limit : D → D) (u w v : D) : Bool :=
  decide (zero < u ∧ zero < v ∧ w ≤ limit (max u v))

def near {D : Type*} [LinearOrder D] (zero : D) (limit ratio : D → D) (u w v : D) : Bool :=
  candidate zero limit u w v && decide (u ≤ ratio v ∧ v ≤ ratio u)

theorem candidate_symm {D : Type*} [LinearOrder D] (zero : D) (limit : D → D) (u w v : D) :
    candidate zero limit u w v = candidate zero limit v w u := by
  simp [candidate, max_comm, and_left_comm]

theorem near_symm {D : Type*} [LinearOrder D] (zero : D) (limit ratio : D → D) (u w v : D) :
    near zero limit ratio u w v = near zero limit ratio v w u := by
  rw [near, near, candidate_symm zero limit u w v]
  simp [and_comm]

/-- One edge pass to make the union stream, omitting failed tests. -/
def pairs {D : Type*} (es : OriginalRows.Input n m D) (test : D → D → D → Bool)
    (prices : Fin n → D) : List (Fin n × Fin n) :=
  (List.finRange m).filterMap fun i =>
    let e := es.get i
    if test (prices e.left) e.weight (prices e.right) then some (e.left,e.right) else none

theorem pairs_size {D : Type*} (es : OriginalRows.Input n m D) (test : D → D → D → Bool)
    (prices : Fin n → D) : (pairs es test prices).length ≤ m :=
  (List.length_filterMap_le _ _).trans_eq List.length_finRange

theorem pairs_mem {D : Type*} (es : OriginalRows.Input n m D) (test : D → D → D → Bool)
    (prices : Fin n → D) (x y : Fin n) : (x,y) ∈ pairs es test prices ↔
    ∃ i : Fin m, (es.get i).left = x ∧ (es.get i).right = y ∧
      test (prices x) (es.get i).weight (prices y) = true := by
  rw [pairs, List.mem_filterMap]
  constructor
  · rintro ⟨i,_,hi⟩
    dsimp only at hi
    split at hi
    · rename_i h
      obtain ⟨l,r⟩ := Prod.mk.inj (Option.some.inj hi)
      exact ⟨i,l,r,by simpa only [l,r] using h⟩
    · simp at hi
  · rintro ⟨i,l,r,h⟩
    exact ⟨i,List.mem_finRange i,by simp [l,r,h]⟩

theorem arc_iff {D : Type*} (es : OriginalRows.Input n m D) (test : D → D → D → Bool)
    (symm : ∀ u w v, test u w v = test v w u) (prices : Fin n → D) (x y : Fin n) :
    ThresholdComponents.arc (pairs es test prices) x y ↔
    ∃ i : Fin m, OriginalOutput.Incident (OriginalRows.graph es) i x (es.get i).weight y ∧
      test (prices x) (es.get i).weight (prices y) = true := by
  constructor
  · rintro (fwd | rev)
    · obtain ⟨i,l,r,h⟩ := (pairs_mem es test prices x y).mp fwd
      exact ⟨i,⟨es.get i,rfl,rfl,.inl ⟨l,r⟩⟩,h⟩
    · obtain ⟨i,l,r,h⟩ := (pairs_mem es test prices y x).mp rev
      exact ⟨i,⟨es.get i,rfl,rfl,.inr ⟨l,r⟩⟩,(symm _ _ _).trans h⟩
  · rintro ⟨i,⟨e,he,_,dir⟩,h⟩
    cases Option.some.inj he
    rcases dir with ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl ((pairs_mem es test prices x y).mpr ⟨i,l,r,h⟩)
    · exact .inr ((pairs_mem es test prices y x).mpr ⟨i,l,r,(symm _ _ _).trans h⟩)

def components {D : Type*} (es : OriginalRows.Input n m D) (test : D → D → D → Bool)
    (prices : Fin n → D) : Vector (Fin n) n :=
  ExecutableFrontend.componentLabels (pairs es test prices)

theorem components_cost {D : Type*} (es : OriginalRows.Input n m D) (test : D → D → D → Bool)
    (prices : Fin n → D) :
    (ExecutableFrontend.componentRun (pairs es test prices)).2 ≤
      8 * (m+n) + n * (Accounting.L n+3) := by
  have work := ExecutableFrontend.component_run_cost (pairs es test prices)
  have length := pairs_size es test prices
  exact work.trans (by omega)

/-- Read every component label once and increment its direct-address count. -/
def addCounts (labels : Vector (Fin n) n) (seen : List (Fin n)) (counts : Vector Nat n) :
    Vector Nat n :=
  seen.foldl (fun table v =>
    let root := labels.get v
    table.set root.val (table.get root + 1) root.isLt) counts

theorem addCounts_get (labels : Vector (Fin n) n) (seen : List (Fin n)) (counts : Vector Nat n)
    (root : Fin n) :
    (addCounts labels seen counts).get root =
      counts.get root + ((seen.map labels.get).count root) := by
  induction seen generalizing counts with
  | nil => simp [addCounts]
  | cons x xs ih =>
    unfold addCounts
    rw [List.foldl_cons]
    change (addCounts labels xs (counts.set (labels.get x).val
      (counts.get (labels.get x) + 1) (labels.get x).isLt)).get root = _
    rw [ih]
    by_cases h : labels.get x = root
    · rw [h]
      change (counts.set root.val (counts.get root + 1) root.isLt)[root.val] + _ = _
      rw [Vector.getElem_set_self]
      simp only [List.map_cons, h, List.count_cons, beq_self_eq_true, ite_true]
      omega
    · have diff : (labels.get x).val ≠ root.val := fun e => h (Fin.ext e)
      change (counts.set (labels.get x).val (counts.get (labels.get x) + 1)
        (labels.get x).isLt)[root.val] + _ = _
      rw [Vector.getElem_set_ne _ _ diff]
      simp only [List.map_cons, List.count_cons, beq_iff_eq, h, ite_false, Nat.add_zero]
      rfl

def sizeTable (labels : Vector (Fin n) n) : Vector Nat n :=
  addCounts labels (List.finRange n) (Vector.replicate n 0)

theorem sizeTable_get (labels : Vector (Fin n) n) (root : Fin n) :
    (sizeTable labels).get root = ((List.finRange n).map labels.get).count root := by
  rw [sizeTable, addCounts_get]
  change (Vector.replicate n 0)[root.val] + _ = _
  simp

def isLive {D : Type*} [LinearOrder D] (zero : D) (prices : Fin n → D)
    (labels : Vector (Fin n) n) (counts : Vector Nat n) (k : Nat) (x : Fin n) : Bool :=
  decide (zero < prices x ∧ counts.get (labels.get x) < k)

/-- Select live vertices without a traversal per vertex. -/
def live {D : Type*} [LinearOrder D] (zero : D) (prices : Fin n → D) (labels : Vector (Fin n) n)
    (k : Nat) : List (Fin n) :=
  let counts := sizeTable labels
  (List.finRange n).filter (isLive zero prices labels counts k)

theorem live_iff {D : Type*} [LinearOrder D] (zero : D) (prices : Fin n → D)
    (labels : Vector (Fin n) n) (k : Nat) (x : Fin n) :
    x ∈ live zero prices labels k ↔ zero < prices x ∧
      ((List.finRange n).map labels.get).count (labels.get x) < k := by
  simp [live, isLive, List.mem_finRange, sizeTable_get]

def candidateMask {D : Type*} [LinearOrder D] (es : OriginalRows.Input n m D)
    (zero : D) (limit : D → D) (prices : Fin n → D) (enabled : Fin n → Bool) : Vector Bool m :=
  Vector.ofFn fun i =>
    let e := es.get i
    enabled e.left && enabled e.right && candidate zero limit (prices e.left) e.weight (prices e.right)

theorem candidateMask_get {D : Type*} [LinearOrder D] (es : OriginalRows.Input n m D)
    (zero : D) (limit : D → D) (prices : Fin n → D) (enabled : Fin n → Bool) (i : Fin m) :
    (candidateMask es zero limit prices enabled).get i =
      (enabled (es.get i).left && enabled (es.get i).right &&
        candidate zero limit (prices (es.get i).left) (es.get i).weight (prices (es.get i).right)) :=
  Vector.getElem_ofFn i.isLt

open NativeGrouping (hardeningInput number number_bound number_surjective_below oldPrice_number physical_number)

variable (es : Edges n m) (prices : Fin n → ℝ≥0) (k d : Nat) (hd : 0 < d) (G A : ℝ≥0)
  (M H₀ : ℝ)

private noncomputable def nearTest : ℝ≥0 → ℝ≥0 → ℝ≥0 → Bool :=
  near 0 (fun q => 4*G*q) (fun q => A*q)

noncomputable def nearPairs : List (Fin n × Fin n) :=
  pairs es (nearTest G A) prices

/-- The native pass receives only the edge array, prices and fixed multipliers. -/
noncomputable def nearLabels : Vector (Fin n) n :=
  components es (nearTest G A) prices

local notation "I" => hardeningInput es prices k d hd G A M H₀

private theorem near_edge_iff (x y : Fin n) :
    ThresholdComponents.arc (nearPairs es prices G A) x y ↔
      Near (I).edges (I).oldPrice (I).G (I).A (number prices x) (number prices y) := by
  rw [nearPairs, arc_iff es (nearTest G A) (near_symm 0 _ _) prices x y]
  have xp := oldPrice_number es prices k d hd G A M H₀ x
  have yp := oldPrice_number es prices k d hd G A M H₀ y
  have eq (w : ℝ≥0) :
      nearTest G A (prices x) w (prices y) = true ↔
        Candidate (I).oldPrice (I).G (number prices x) w (number prices y) ∧
        ((I).oldPrice (number prices x) : ℝ) ≤ (I).A * ((I).oldPrice (number prices y) : ℝ) ∧
        ((I).oldPrice (number prices y) : ℝ) ≤ (I).A * ((I).oldPrice (number prices x) : ℝ) := by
    simp only [nearTest, near, candidate, Bool.and_eq_true, decide_eq_true_eq, Candidate, xp, yp]
    change (0 < prices x ∧ 0 < prices y ∧ w ≤ 4*G*max (prices x) (prices y)) ∧
      (prices x ≤ A*prices y ∧ prices y ≤ A*prices x) ↔ _
    change _ ↔ (0 < prices x ∧ 0 < prices y ∧ (w:ℝ) ≤ 4*(G:ℝ)*max (prices x:ℝ) (prices y:ℝ)) ∧
      ((prices x:ℝ) ≤ (A:ℝ)*(prices y:ℝ) ∧ (prices y:ℝ) ≤ (A:ℝ)*(prices x:ℝ))
    norm_cast
  constructor
  · rintro ⟨id,edge,test⟩
    exact ⟨_,(physical_number es prices k d hd G A M H₀ x y _).mpr ⟨_,edge⟩,(eq _).mp test⟩
  · rintro ⟨w,edge,test⟩
    obtain ⟨id,e,he,ew,ends⟩ := (physical_number es prices k d hd G A M H₀ x y _).mp edge
    cases Option.some.inj he
    subst w
    exact ⟨id,⟨_,rfl,rfl,ends⟩,(eq _).mpr test⟩

theorem near_labels_iff (x y : Fin n) :
    (nearLabels es prices G A).get x = (nearLabels es prices G A).get y ↔
      Connected (I).edges (I).oldPrice (I).G (I).A (number prices x) (number prices y) := by
  have base := ExecutableFrontend.componentLabels_iff (nearPairs es prices G A) x y
  change _ ↔ Relation.ReflTransGen _ _ _
  rw [show nearLabels es prices G A = ExecutableFrontend.componentLabels (nearPairs es prices G A) from rfl,
    base]
  clear base
  constructor
  · intro path
    induction path with
    | nil => exact .refl
    | cons first _ rest => exact .head ((near_edge_iff es prices k d hd G A M H₀ _ _).mp first) rest
  · intro path
    generalize yi : number prices y = z at path
    induction path generalizing y with
    | refl =>
      have same := NativeGrouping.number_injective prices yi
      subst y
      exact .nil _
    | @tail middle final _ last ih =>
      have mid : middle < n := by
        obtain ⟨_,⟨edge,hEdge,_,ends⟩,_,_,_⟩ := last
        have valid := (I).valid edge hEdge
        change edge.left < n ∧ edge.right < n at valid
        rcases ends with ⟨a,_⟩ | ⟨_,b⟩ <;> omega
      obtain ⟨v,hv⟩ := number_surjective_below prices mid
      have earlier := ih v hv
      have e : ThresholdComponents.arc (nearPairs es prices G A) v y :=
        (near_edge_iff es prices k d hd G A M H₀ v y).mpr (by simpa only [hv,yi] using last)
      exact earlier.append (.cons e (.nil _))

theorem near_work :
    (ExecutableFrontend.componentRun (nearPairs es prices G A)).2 ≤
      8 * (m+n) + n * (Accounting.L n+3) :=
  components_cost es (nearTest G A) prices

theorem near_size (x : Fin n) :
    (sizeTable (nearLabels es prices G A)).get ((nearLabels es prices G A).get x) =
      (RealGroupingGuard.nearComponent n (I).edges (I).oldPrice (I).G (I).A
        (number prices x)).length := by
  classical
  let labels := nearLabels es prices G A
  let p := fun i => decide (Connected (I).edges (I).oldPrice (I).G (I).A (number prices x) i)
  change (sizeTable labels).get (labels.get x) = ((List.range n).filter p).length
  have order := ((I).enumerates.filter p).length_eq
  change (((List.finRange n).map (number prices)).filter p).length = ((List.range n).filter p).length at order
  rw [← order, List.filter_map, List.length_map, sizeTable_get, List.count_eq_length_filter,
    List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq, p]
  exact eq_comm.trans (near_labels_iff es prices k d hd G A M H₀ x y)

theorem live_number :
    (live 0 prices (nearLabels es prices G A) k).map (number prices) = (I).live := by
  classical
  let labels := nearLabels es prices G A
  unfold RealGroupingGuard.Input.live
  change (live 0 prices labels k).map (number prices) =
    ((List.finRange n).map (number prices)).filter _
  rw [List.filter_map]
  unfold live
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [isLive, decide_eq_true_eq, Function.comp_apply, oldPrice_number, RealGroupingGuard.large]
  rw [near_size es prices k d hd G A M H₀ x]
  exact and_congr_right (fun _ => not_le.symm)

open SSSP.OrderedGrouping

noncomputable def mask : Vector Bool m :=
  let labels := nearLabels es prices G A
  let counts := sizeTable labels
  candidateMask es 0 (fun q => 4*G*q) prices (isLive 0 prices labels counts k)

theorem kept_pair (i : Fin m) :
    (mask es prices k G A).get i = true ↔
      number prices (es.get i).left ∈ (I).live ∧ number prices (es.get i).right ∈ (I).live ∧
      Candidate (I).oldPrice (I).G (number prices (es.get i).left) (es.get i).weight
        (number prices (es.get i).right) := by
  have test (x : Fin n) : isLive 0 prices (nearLabels es prices G A)
      (sizeTable (nearLabels es prices G A)) k x = true ↔ number prices x ∈ (I).live := by
    rw [← live_number es prices k d hd G A M H₀]
    constructor
    · intro h
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_finRange x,h⟩,rfl⟩
    · rintro h
      obtain ⟨z,hz,zx⟩ := List.mem_map.mp h
      have same := NativeGrouping.number_injective prices zx
      subst z
      exact (List.mem_filter.mp hz).2
  rw [mask, candidateMask_get]
  simp only [Bool.and_eq_true, test, candidate, decide_eq_true_eq, Candidate, oldPrice_number]
  change (_ ∧ _) ∧ (_ ∧ _ ∧ (es.get i).weight ≤ 4*G*max _ _) ↔
    _ ∧ _ ∧ (_ ∧ _ ∧ ((es.get i).weight:ℝ) ≤ 4*(G:ℝ)*max _ _)
  norm_cast
  exact and_assoc

theorem rank_pairs :
    NativeGrouping.rankPairs es (mask es prices k G A) prices = (I).pairs := by
  classical
  unfold NativeGrouping.rankPairs RealGroupingGuard.Input.pairs
  change _ = ((List.ofFn _).filter _).map _
  simp only [List.ofFn_eq_map, List.filter_map, List.map_map]
  apply congrArg
  apply List.filter_congr
  intro i _
  exact Bool.eq_iff_iff.mpr ((kept_pair es prices k d hd G A M H₀ i).trans
    (by simp))

/-- Execute the comparison grouping after the near-component pass, using only
native vertex and edge addresses. -/
noncomputable def grouping : Comparison.Answer (Fin n) :=
  let labels := nearLabels es prices G A
  let counts := sizeTable labels
  let enabled := isLive 0 prices labels counts k
  let seeds := (List.finRange n).filter enabled
  let keep := candidateMask es 0 (fun q => 4*G*q) prices enabled
  NativeGrouping.runIndexed prices (NativeGrouping.selectedNeighbors es keep) d seeds

structure Prepared (n m : Nat) where
  near : Vector (Fin n) n
  keep : Vector Bool m
  answer : Comparison.Answer (Fin n)

/-- Cache the components and candidate flags for both grouping and all later
hardening passes. The caller supplies the two fixed scaling circuits. -/
def prepare {D : Type*} [LinearOrder D] (input : OriginalRows.Input n m D)
    (zero : D) (limit ratio : D → D) (keyPrices : Fin n → D) (cap half : Nat) : Prepared n m :=
  let labels := components input (near zero limit ratio) keyPrices
  let counts := sizeTable labels
  let enabled := isLive zero keyPrices labels counts cap
  let seeds := (List.finRange n).filter enabled
  let keep := candidateMask input zero limit keyPrices enabled
  ⟨labels,keep,NativeGrouping.runIndexed keyPrices (NativeGrouping.selectedNeighbors input keep) half seeds⟩

noncomputable def prepareReal : Prepared n m :=
  prepare es 0 (fun r => 4*G*r) (fun r => A*r) prices k d

theorem prepare_real_outputs :
    (prepareReal es prices k d G A).near = nearLabels es prices G A ∧
    (prepareReal es prices k d G A).keep = mask es prices k G A ∧
    (prepareReal es prices k d G A).answer = grouping es prices k d G A :=
  ⟨rfl,rfl,rfl⟩

theorem grouping_transport :
    (grouping es prices k d G A).rename (number prices) =
      Comparison.run Refinement.natLT (adjacency (I).pairs) d (I).live := by
  rw [← live_number es prices k d hd G A M H₀]
  unfold grouping
  rw [NativeGrouping.runIndexed_eq _ _ d hd (NativeGrouping.selectedNeighbors_symm _ _) _
    ((List.nodup_finRange n).filter _)]
  refine (Comparison.run_rename (NativeGrouping.embedding prices) ?_ d _).symm
  intro x
  rw [← rank_pairs es prices k d hd G A M H₀]
  exact (NativeGrouping.selected_rank_row es (mask es prices k G A) prices x).symm

/-- The literal grouping output has the purchased witnesses and closer
assignments of the declarative hardening stage. -/
theorem grouping_certificate :
    let result := (grouping es prices k d G A).rename (number prices)
    result.purchases = (I).cover.pivots ∧
      ∃ bs : List (Comparison.Block Nat),
        bs.map (Refinement.readBlock n) = (I).cover.blocks ∧
        result.blocks =
          bs.map (Comparison.finishBlock Refinement.natLT (adjacency (I).pairs) (I).live bs) ∧
        ∀ b ∈ bs,
          let out := Comparison.finishBlock Refinement.natLT (adjacency (I).pairs) (I).live bs b
          (out.map Prod.fst).Perm b.members ∧
            ∀ z o, (z,o) ∈ out → o = (I).cover.closer z := by
  classical
  have distinct : (I).live.Nodup := by
    unfold RealGroupingGuard.Input.live
    exact ((I).enumerates.nodup_iff.mpr List.nodup_range).filter _
  have bound : ∀ x ∈ (I).live, x < n := by
    intro x hx
    change x ∈ (I).order.filter _ at hx
    exact List.mem_range.mp ((I).enumerates.mem_iff.mp (List.mem_filter.mp hx).1)
  have cover_eq : (I).cover =
      terminalCover (n := n) hd (adjacency (I).pairs) (adjacency_symm (I).pairs)
        (I).live distinct bound := by rfl
  dsimp only
  rw [grouping_transport es prices k d hd G A M H₀, cover_eq]
  exact Refinement.run_same (n := n) hd (adjacency (I).pairs) (adjacency_symm (I).pairs)
    (I).live distinct bound

end UndirectedSSSP.NativeHardening
