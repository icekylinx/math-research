import ReferenceDetourIndex
import OriginalSSSP

/-! Assemble the radial auxiliary reference from individually tested full
reference rows, before taking cheapest representatives of host pairs. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialAuxiliary

open scoped NNReal
open OriginalOutput (Edge Incident OriginalWalk Reachable IsDistance)
open ReferenceDetours (FullId Host pivotHost)
open TruncatedPrim (tail head)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

abbrev Detours (out : Result) := Vector ℝ≥0 out.reference.rows.length
abbrev ReducedId (out : Result) := ReferenceCorridors.EdgeId out

def Eligible (out : Result) (eta : ℝ≥0) (d : Detours out) (i : FullId out) : Prop :=
  d.get i ≤ eta * (out.reference.edges.get i).weight

private def admitted (out : Result) (eta : ℝ≥0) (d : Detours out) : List (FullId out) :=
  (List.finRange out.reference.rows.length).filter fun i =>
    decide (d.get i ≤ eta * (out.reference.edges.get i).weight)

private theorem admitted_iff (out : Result) (eta : ℝ≥0) (d : Detours out) (i : FullId out) :
    i ∈ admitted out eta d ↔ Eligible out eta d i := by simp [admitted, Eligible]

private def asVector (xs : List U) : Vector U xs.length :=
  ⟨xs.toArray,by simp⟩

private theorem asVector_read (xs : List U) (i : Fin xs.length) :
    (asVector xs).get i = xs[i.val] := by
  simp [asVector,Vector.get]

def pricedRow (out : Result) (d : Detours out) (i : FullId out) : Edge (Host out) ℝ≥0 :=
  let edge := out.reference.edges.get i
  ⟨edge.left,edge.right,edge.weight + d.get i⟩

structure Selected (out : Result) where
  count : Nat
  ids : Vector (FullId out) count
  rows : OriginalSSSP.Edges out.reference.index.size count

/-- Test every full row separately. The host-pair reducer sees only admitted
rows, with their auxiliary costs and a retained pointer to each full ID. -/
def select (out : Result) (eta : ℝ≥0) (d : Detours out) : Selected out :=
  let ids := asVector (admitted out eta d)
  let candidates := ids.map (pricedRow out d)
  let winners := HostReferencePairs.representativeIds candidates
  ⟨_,winners.map ids.get,winners.map candidates.get⟩

/-- Parallel collapse retains at most one row per admitted original row,
in the literal auxiliary storage. -/
theorem selected_count_le (out : Result) (eta : ℝ≥0) (d : Detours out) :
    (select out eta d).count≤out.reference.rows.length := by
  let ids := asVector (admitted out eta d)
  let candidates := ids.map (pricedRow out d)
  have groups := HostReferencePairs.comparisons candidates
  have bound : (HostReferencePairs.representatives candidates).length≤(admitted out eta d).length := by
    simp only [HostReferencePairs.representatives,List.length_map]
    omega
  exact bound.trans ((List.length_filter_le _ _).trans_eq List.length_finRange)

theorem selected_read (out : Result) (eta : ℝ≥0) (d : Detours out)
    (i : Fin (select out eta d).count) :
    (select out eta d).rows.get i = pricedRow out d ((select out eta d).ids.get i) := by
  let ids := asVector (admitted out eta d)
  let winners := HostReferencePairs.representativeIds (ids.map (pricedRow out d))
  change (winners.map (ids.map (pricedRow out d)).get).get i = pricedRow out d ((winners.map ids.get).get i)
  rw [show (winners.map (ids.map (pricedRow out d)).get).get i =
    (ids.map (pricedRow out d)).get (winners.get i) from Vector.getElem_map _ i.isLt]
  rw [show (winners.map ids.get).get i = ids.get (winners.get i) from Vector.getElem_map _ i.isLt]
  exact Vector.getElem_map _ (winners.get i).isLt

theorem selected_admitted (out : Result) (eta : ℝ≥0) (d : Detours out)
    (i : Fin (select out eta d).count) :
    Eligible out eta d ((select out eta d).ids.get i) := by
  let ids := asVector (admitted out eta d)
  let winners := HostReferencePairs.representativeIds (ids.map (pricedRow out d))
  change Eligible out eta d ((winners.map ids.get).get i)
  rw [show (winners.map ids.get).get i = ids.get (winners.get i) from Vector.getElem_map _ i.isLt]
  exact (admitted_iff out eta d _).mp (by rw [asVector_read]; exact List.getElem_mem (winners.get i).isLt)

private theorem selected_price_le (out : Result) (eta : ℝ≥0) (d : Detours out)
    (i : FullId out) (yes : Eligible out eta d i) :
    (pricedRow out d i).weight ≤ (1 + eta) * (out.reference.edges.get i).weight := by
  rw [add_mul, one_mul]
  exact add_le_add le_rfl yes

/-- Every admitted full row has an admitted cheapest representative on the
same unordered host pair, with weight at most the row's support plus detour. -/
theorem selected_covers (out : Result) (eta : ℝ≥0) (d : Detours out)
    (i : FullId out) (yes : Eligible out eta d i) :
    ∃ j : Fin (select out eta d).count,
      let edge := (select out eta d).rows.get j
      let original := out.reference.edges.get i
      (edge.left = original.left ∧ edge.right = original.right ∨
        edge.left = original.right ∧ edge.right = original.left) ∧
      edge.weight ≤ (pricedRow out d i).weight := by
  let ids := asVector (admitted out eta d)
  obtain ⟨ord,bound,read⟩ := List.mem_iff_getElem.mp ((admitted_iff out eta d i).mpr yes)
  let slot : Fin (admitted out eta d).length := ⟨ord,bound⟩
  let candidates := ids.map (pricedRow out d)
  have source : candidates.get slot = pricedRow out d i := by
    change (ids.map (pricedRow out d)).get slot = _
    rw [show (ids.map (pricedRow out d)).get slot = pricedRow out d (ids.get slot)
      from Vector.getElem_map _ bound]
    rw [asVector_read]
    exact congrArg (pricedRow out d) read
  obtain ⟨j,same,cheap⟩ := HostReferencePairs.reduced_ends candidates slot
  rw [source] at same cheap
  exact ⟨j,same,cheap⟩

/-- Declare one auxiliary row for every actual uncut owner-tree ID. These
rows retain their original single-edge prices, independently of the radial
test and parallel collapse. -/
def armRows (out : Result) :
    OriginalSSSP.Edges out.reference.index.size (ReferenceOwners.uncut out).length :=
  (asVector (ReferenceOwners.uncut out)).map (HostReferencePairs.reduce out.reference.edges).get

def project (out : Result) (x : Host out) : Fin (out.reference.index.size + 1) :=
  if ReferenceCorridors.pivotBits out x then 0 else x.succ

def projectRow (out : Result) (row : Edge (Host out) ℝ≥0) :
    Edge (Fin (out.reference.index.size + 1)) ℝ≥0 :=
  ⟨project out row.left,project out row.right,row.weight⟩

/-- The identified pivot root is zero. Only admitted representative edges
and the preserved owner arm edges occur in this auxiliary graph. -/
def auxiliary (out : Result) (eta : ℝ≥0) (d : Detours out) :
    OriginalSSSP.Edges (out.reference.index.size + 1)
      ((select out eta d).count + (ReferenceOwners.uncut out).length) :=
  let picked := select out eta d
  (picked.rows.map (projectRow out)) ++ ((armRows out).map (projectRow out))

theorem auxiliary_radial_row (out : Result) (eta : ℝ≥0) (d : Detours out)
    (j : Fin (select out eta d).count) :
    (auxiliary out eta d).get (j.castAdd (ReferenceOwners.uncut out).length) =
      projectRow out ((select out eta d).rows.get j) := by
  let left := (select out eta d).rows.map (projectRow out)
  let right := (armRows out).map (projectRow out)
  change (left ++ right)[j.val]'(j.castAdd (ReferenceOwners.uncut out).length).isLt = _
  rw [Vector.getElem_append_left j.isLt]
  exact Vector.getElem_map _ j.isLt

theorem auxiliary_arm_row (out : Result) (eta : ℝ≥0) (d : Detours out)
    (j : Fin (ReferenceOwners.uncut out).length) :
    (auxiliary out eta d).get (j.natAdd (select out eta d).count) =
      projectRow out ((armRows out).get j) := by
  let left := (select out eta d).rows.map (projectRow out)
  let right := (armRows out).map (projectRow out)
  change (left ++ right)[(select out eta d).count + j.val]'(j.natAdd (select out eta d).count).isLt = _
  rw [Vector.getElem_append_right _ (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  exact Vector.getElem_map _ j.isLt

/-- On the compiled graph, each admitted original row has a real auxiliary
incidence of price at most `(1 + eta)` times its own support. -/
theorem auxiliary_support (out : Result) (eta : ℝ≥0) (d : Detours out)
    (i : FullId out) (yes : Eligible out eta d i) :
    ∃ id w, Incident (OriginalSSSP.Graph (auxiliary out eta d)) id
      (project out (out.reference.edges.get i).left) w
      (project out (out.reference.edges.get i).right) ∧
      w ≤ (1+eta) * (out.reference.edges.get i).weight := by
  obtain ⟨j,ends,cheap⟩ := selected_covers out eta d i yes
  let row := (select out eta d).rows.get j
  refine ⟨j.castAdd _,row.weight,⟨projectRow out row,congrArg some (auxiliary_radial_row out eta d j),
    rfl,?_⟩,cheap.trans (selected_price_le out eta d i yes)⟩
  rcases ends with ⟨left,right⟩ | ⟨left,right⟩
  · exact Or.inl ⟨congrArg (project out) left,congrArg (project out) right⟩
  · exact Or.inr ⟨congrArg (project out) left,congrArg (project out) right⟩

private abbrev TreeGraph (out : Result) :=
  ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges)

theorem arm_support (out : Result) (eta : ℝ≥0) (d : Detours out) (step : TruncatedPrim.Dart
    (HostReferencePairs.representatives out.reference.edges).length)
    (kept : step.1 ∈ ReferenceOwners.uncut out) :
    ∃ id, Incident (OriginalSSSP.Graph (auxiliary out eta d)) id
      (project out (tail (TreeGraph out) step)) (ReferenceCorridors.price out step)
      (project out (head (TreeGraph out) step)) := by
  obtain ⟨ord,within,here⟩ := List.mem_iff_getElem.mp kept
  let j : Fin (ReferenceOwners.uncut out).length := ⟨ord,within⟩
  let row := (HostReferencePairs.reduce out.reference.edges).get step.1
  have picked : (armRows out).get j = row := by
    change ((asVector (ReferenceOwners.uncut out)).map (HostReferencePairs.reduce out.reference.edges).get).get j = _
    rw [show ((asVector (ReferenceOwners.uncut out)).map (HostReferencePairs.reduce out.reference.edges).get).get j =
      (HostReferencePairs.reduce out.reference.edges).get ((asVector (ReferenceOwners.uncut out)).get j)
      from Vector.getElem_map _ within]
    rw [asVector_read]
    exact congrArg (HostReferencePairs.reduce out.reference.edges).get here
  refine ⟨j.natAdd _,projectRow out row,congrArg some ((auxiliary_arm_row out eta d j).trans
    (congrArg (projectRow out) picked)),rfl,?_⟩
  rcases step with ⟨i,dir⟩
  cases dir
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

/-- The selected representative retains its exact physical support and an
attained owner detour paid by its auxiliary overcharge. -/
theorem selected_physical (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (j : Fin (select out eta (ReferenceDetourIndex.price out positive)).count) :
    let d := ReferenceDetourIndex.price out positive
    let selected := select out eta d
    let id := selected.ids.get j
    let full := out.reference.edges.get id
    let a := ReferenceOwnerCoverage.arm out full.left
    let b := ReferenceOwnerCoverage.arm out full.right
    OriginalWalk out.reference.graph full.left full.right full.weight ∧
      ∃ cost, OriginalWalk out.reference.graph (pivotHost out a.owner) (pivotHost out b.owner) cost ∧
        full.weight + cost ≤ (selected.rows.get j).weight := by
  let d := ReferenceDetourIndex.price out positive
  let selected := select out eta d
  let id := selected.ids.get j
  let full := out.reference.edges.get id
  let a := ReferenceOwnerCoverage.arm out full.left
  let b := ReferenceOwnerCoverage.arm out full.right
  have saved : (selected.rows.get j).weight = full.weight + d.get id := by
    exact congrArg Edge.weight (selected_read out eta d j)
  refine ⟨ReferenceDetours.row_walk out id,?_⟩
  by_cases same : a.owner = b.owner
  · refine ⟨0,?_,?_⟩
    · rw [same]
      exact .nil
    · rw [saved]
      exact add_le_add le_rfl zero_le
  · obtain ⟨slot,read,chosen,price,cost,walk,bound⟩ :=
      (ReferenceDetourIndex.price_exact out positive id).2 same
    exact ⟨cost,walk,saved ▸ add_le_add le_rfl bound⟩

/-- Native construction uses the cached full-ID detour table. -/
def compile (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) :=
  auxiliary out eta (ReferenceDetourIndex.price out positive)

theorem compiled_support (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (i : FullId out) (yes : Eligible out eta (ReferenceDetourIndex.price out positive) i) :
    ∃ id w, Incident (OriginalSSSP.Graph (compile out eta positive)) id
      (project out (out.reference.edges.get i).left) w
      (project out (out.reference.edges.get i).right) ∧
      w ≤ (1+eta) * (out.reference.edges.get i).weight :=
  auxiliary_support out eta (ReferenceDetourIndex.price out positive) i yes

private theorem original_arm_support (out : Result) (eta : ℝ≥0) (d : Detours out)
    {x y : Host out} {i : ReducedId out}
    (kept : i ∈ ReferenceOwners.uncut out)
    (physical : Incident (OriginalRows.graph (HostReferencePairs.reduce out.reference.edges))
      i x ((HostReferencePairs.reduce out.reference.edges).get i).weight y) :
    ∃ id, Incident (OriginalSSSP.Graph (auxiliary out eta d)) id (project out x)
      ((HostReferencePairs.reduce out.reference.edges).get i).weight (project out y) := by
  obtain ⟨row,read,_,ends⟩ := physical
  have same := Option.some.inj read
  subst row
  rcases ends with ⟨lo,hi⟩ | ⟨hi,lo⟩
  · have supports := arm_support out eta d (i,false) kept
    change ∃ id, Incident _ id (project out ((HostReferencePairs.reduce out.reference.edges).get i).left)
      ((HostReferencePairs.reduce out.reference.edges).get i).weight
      (project out ((HostReferencePairs.reduce out.reference.edges).get i).right) at supports
    rwa [lo,hi] at supports
  · have supports := arm_support out eta d (i,true) kept
    change ∃ id, Incident _ id (project out ((HostReferencePairs.reduce out.reference.edges).get i).right)
      ((HostReferencePairs.reduce out.reference.edges).get i).weight
      (project out ((HostReferencePairs.reduce out.reference.edges).get i).left) at supports
    rwa [hi,lo] at supports

private theorem owner_trace_step (out : Result) {item : ReferenceOwners.Item out}
    (found : item ∈ (ReferenceOwners.trace out).items) :
    ReferenceCorridors.pivotBits out item.record.site = true ∨
      ∃ prior ∈ (ReferenceOwners.trace out).items, prior.record.depth < item.record.depth ∧
        ∃ id, (item.record.site,id) ∈ ReferenceOwners.adjacency out prior.record.site := by
  have visited : item.record ∈ (ReferenceOwners.trace out).items.map ReferenceOwners.Item.record :=
    List.mem_map.mpr ⟨item,found,rfl⟩
  rw [ReferenceOwners.trace_records] at visited
  rcases Discovery.provenance _ _ _ _ visited with initial | ⟨r,old,child⟩
  · left
    obtain ⟨seed,seeded,record⟩ := List.mem_map.mp initial
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp seeded
    rw [← record]
    exact (ReferenceCorridors.pivot_at out (pivotHost out j)).mpr
      ((ReferenceDetours.pivot_host_site out j).symm ▸ ReferenceDetours.pivot_mem out j)
  · right
    rw [← ReferenceOwners.trace_records] at old
    obtain ⟨prior,listed,rfl⟩ := List.mem_map.mp old
    obtain ⟨⟨y,id⟩,present,exactRecord⟩ := List.mem_map.mp child
    have depth : prior.record.depth + 1 = item.record.depth := congrArg Discovery.Record.depth exactRecord
    have site : y = item.record.site := congrArg Discovery.Record.site exactRecord
    exact ⟨prior,listed,by omega,id,site ▸ present⟩

/-- The identified pivot root reaches every real host. This uses the actual
post-cut owner discovery and the retained tree incidences, without any
hypothesis that radial rows themselves connect the auxiliary graph. -/
theorem auxiliary_reachable (out : Result) (eta : ℝ≥0) (d : Detours out) (x : Host out) :
    Reachable (OriginalSSSP.Graph (auxiliary out eta d)) 0 (project out x) := by
  have visits (level : Nat) : ∀ item : ReferenceOwners.Item out, item.record.depth = level →
      item ∈ (ReferenceOwners.trace out).items →
      Reachable (OriginalSSSP.Graph (auxiliary out eta d)) 0 (project out item.record.site) := by
    induction level using Nat.strong_induction_on with
    | ind level ih =>
      intro item depth visit
      rcases owner_trace_step out visit with pivot | ⟨prior,seen,shallower,id,belongs⟩
      · have root : project out item.record.site = 0 := by simp [project,pivot]
        rw [root]
        exact ⟨0,.nil⟩
      · obtain ⟨price,available⟩ := ih prior.record.depth (depth ▸ shallower) prior rfl seen
        have edge := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp belongs
        obtain ⟨input,incidence⟩ := original_arm_support out eta d edge.2.1 edge.1
        exact ⟨_,.snoc available incidence trivial⟩
  obtain ⟨item,saved⟩ := ReferenceOwnerCoverage.complete out x
  obtain ⟨member,site⟩ := (ReferenceOwners.recovered out x item).mp saved
  exact site ▸ visits item.record.depth item rfl member

/-- Exact analytical distances in the compiled auxiliary graph. The
construction does not use this reference shortest-path procedure. -/
def J (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) (x : Host out) : ℝ≥0 :=
  (OriginalSSSP.labels (compile out eta positive) 0 (project out x)).getD 0

theorem J_exact (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) (x : Host out) :
    IsDistance (OriginalSSSP.Graph (compile out eta positive)) 0 (project out x) (J out eta positive x) := by
  obtain ⟨w,path⟩ := auxiliary_reachable out eta (ReferenceDetourIndex.price out positive) x
  obtain ⟨value,found,_⟩ := OriginalSSSP.reachable_label path
  have label : OriginalSSSP.labels (compile out eta positive) 0 (project out x) = some value := found
  rw [J,label]
  exact OriginalSSSP.exact_label found

theorem J_lipschitz (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (i : FullId out) (yes : Eligible out eta (ReferenceDetourIndex.price out positive) i) :
    let edge := out.reference.edges.get i
    |(J out eta positive edge.left : ℝ) - (J out eta positive edge.right : ℝ)| ≤
      ((1+eta) * edge.weight : ℝ≥0) := by
  let edge := out.reference.edges.get i
  have first := J_exact out eta positive edge.left
  have second := J_exact out eta positive edge.right
  obtain ⟨id,w,incidence,paid⟩ := compiled_support out eta positive i yes
  have firstBound := first.2 _ (.snoc second.1 incidence.reverse trivial)
  have secondBound := second.2 _ (.snoc first.1 incidence trivial)
  have xy : (J out eta positive edge.left : ℝ) ≤ (J out eta positive edge.right : ℝ) + (w : ℝ) := by
    exact_mod_cast firstBound
  have yx : (J out eta positive edge.right : ℝ) ≤ (J out eta positive edge.left : ℝ) + (w : ℝ) := by
    exact_mod_cast secondBound
  have cap : (w : ℝ) ≤ (((1+eta) * edge.weight : ℝ≥0) : ℝ) := by exact_mod_cast paid
  dsimp only
  apply abs_le.mpr
  constructor <;> linarith

end UndirectedSSSP.ReferenceRadialAuxiliary
