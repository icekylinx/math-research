import ReferenceRadialReplay
import ReferenceArmMinimax
import HandledBodyAssembly

/-! Compute owner-arm prices from the actual retained parent trace and compare
them with the exact distances in the radial auxiliary graph. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialArms

open scoped NNReal
open OriginalOutput (OriginalWalk Incident)
open ReferenceDetours (Host pivotHost)
open ReferenceRadialAuxiliary (ReducedId project J)
open ReferenceOwners (Item PaidRoute)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included
private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)
private abbrev items (out : Result) := (ReferenceOwners.trace out).items

structure ArmPrice where
  length : ℝ≥0
  radius : ℝ≥0

private def zero : ArmPrice := ⟨0,0⟩

private def extend (weight : ℝ≥0) (arm : ArmPrice) : ArmPrice :=
  ⟨arm.length + weight,max arm.radius weight⟩

private abbrev Prices (out : Result) := Vector ArmPrice out.reference.index.size

private def update (out : Result) (table : Prices out) (item : Item out) : Prices out :=
  let x := item.record.site
  let datum := match item.record.parent with
    | none => zero
    | some (y,id) => extend ((reduced out).get id).weight (table.get y)
  table.set x.val datum x.isLt

/-- Write one length and one bottleneck at every actual host in
parent-before-child order. -/
def prices (out : Result) : Prices out :=
  (items out).foldl (update out) (Vector.replicate _ zero)

private theorem update_at (out : Result) (table : Prices out) (item : Item out) :
    (update out table item).get item.record.site =
      match item.record.parent with
      | none => zero
      | some (y,id) => extend ((reduced out).get id).weight (table.get y) :=
  Vector.getElem_set_self _

private theorem update_other (out : Result) (table : Prices out) (item : Item out)
    (x : Host out) (other : item.record.site ≠ x) :
    (update out table item).get x = table.get x :=
  Vector.getElem_set_ne item.record.site.isLt x.isLt (fun eq => other (Fin.ext eq))

private theorem fold_other (out : Result) (table : Prices out) (xs : List (Item out))
    (x : Host out) (missing : x ∉ xs.map (fun item => item.record.site)) :
    (xs.foldl (update out) table).get x = table.get x := by
  induction xs generalizing table with
  | nil => rfl
  | cons item later ih =>
    rw [List.foldl_cons, ih (update out table item) (fun h => missing (List.mem_cons_of_mem _ h))]
    exact update_other out table item x (fun e => missing (List.mem_cons.mpr (.inl e.symm)))

theorem trace_kind (out : Result) {item : Item out} (found : item ∈ items out) :
    (item.record.parent = none ∧ item.record.depth = 0 ∧
      ReferenceCorridors.pivotBits out item.record.site = true) ∨
    ∃ prior ∈ items out, ∃ id : ReducedId out,
      item.record.parent = some (prior.record.site,id) ∧
      item.record.depth = prior.record.depth + 1 ∧
      (item.record.site,id) ∈ ReferenceOwners.adjacency out prior.record.site := by
  have seen : item.record ∈ (items out).map ReferenceOwners.Item.record :=
    List.mem_map.mpr ⟨item,found,rfl⟩
  rw [ReferenceOwners.trace_records] at seen
  rcases Discovery.provenance _ _ _ _ seen with seeds | ⟨before,seenBefore,arrived⟩
  · left
    obtain ⟨seed,listed,eq⟩ := List.mem_map.mp seeds
    obtain ⟨pivot,_,rfl⟩ := List.mem_map.mp listed
    have mark : ReferenceCorridors.pivotBits out (pivotHost out pivot) = true :=
      (ReferenceCorridors.pivot_at out _).mpr
        ((ReferenceDetours.pivot_host_site out pivot).symm ▸ ReferenceDetours.pivot_mem out pivot)
    rw [← eq]
    exact ⟨rfl,rfl,mark⟩
  · right
    rw [← ReferenceOwners.trace_records] at seenBefore
    obtain ⟨prior,visited,rfl⟩ := List.mem_map.mp seenBefore
    obtain ⟨⟨x,id⟩,real,eq⟩ := List.mem_map.mp arrived
    refine ⟨prior,visited,id,(congrArg Discovery.Record.parent eq).symm,
      (congrArg Discovery.Record.depth eq).symm,?_⟩
    exact (congrArg Discovery.Record.site eq) ▸ real

private theorem prices_value (out : Result) {item : Item out} (found : item ∈ items out) :
    match item.record.parent with
    | none => (prices out).get item.record.site = zero
    | some (y,id) => (prices out).get item.record.site =
        extend ((reduced out).get id).weight ((prices out).get y) := by
  obtain ⟨pre,post,split⟩ := List.append_of_mem found
  let table := pre.foldl (update out) (Vector.replicate _ zero)
  have split' : (ReferenceOwners.trace out).items = pre ++ item :: post := split
  have unique := ReferenceOwners.trace_nodup out
  rw [split',List.map_append,List.map_cons] at unique
  have xMissing : item.record.site ∉ post.map (fun r => r.record.site) :=
    (List.nodup_cons.mp (List.nodup_append.mp unique).2.1).1
  have laterOrder : (item.record :: post.map ReferenceOwners.Item.record).Pairwise
      (fun x y => ∀ id, x.parent ≠ some (y.site,id)) := by
    have sorted := ReferenceOwners.trace_parent_order out
    rw [split',List.map_append,List.map_cons] at sorted
    exact (List.pairwise_append.mp sorted).2.1
  have unfolded (v : Host out) : (prices out).get v =
      (post.foldl (update out) (update out table item)).get v := by
    rw [prices,split,List.foldl_append,List.foldl_cons]
  cases parent : item.record.parent with
  | none =>
    rw [unfolded,fold_other out _ _ _ xMissing,update_at,parent]
  | some data =>
    obtain ⟨y,id⟩ := data
    have yMissing : y ∉ post.map (fun r => r.record.site) := by
      intro occurs
      obtain ⟨r,inPost,site⟩ := List.mem_map.mp occurs
      exact (List.pairwise_cons.mp laterOrder).1 r.record
        (List.mem_map.mpr ⟨r,inPost,rfl⟩) id (site.symm ▸ parent)
    have edge := ReferenceOwners.trace_parent out found parent
    obtain ⟨_,_,_,atY⟩ := edge
    have apart : item.record.site ≠ y := by
      intro eq
      have physical := ((ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp atY).1
      obtain ⟨row,read,_,ends⟩ := physical
      have distinct := out.reference.nonloop (ReferenceCorridors.fullId out id)
      have actual : out.reference.edges.get (ReferenceCorridors.fullId out id)=row :=
        (HostReferencePairs.reduced_row out.reference.edges id).symm.trans (Option.some.inj read)
      rw [actual] at distinct
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · exact distinct (a.trans (eq.symm.trans b.symm))
      · exact distinct (a.trans (eq.trans b.symm))
    rw [unfolded item.record.site,fold_other out _ _ _ xMissing,update_at,parent]
    change extend ((reduced out).get id).weight (table.get y) =
      extend ((reduced out).get id).weight ((prices out).get y)
    rw [unfolded y,fold_other out _ _ _ yMissing,update_other out _ _ _ apart]

theorem parent_radius (out : Result) {item : Item out} (found : item ∈ items out)
    {y : Host out} {id : ReducedId out} (parent : item.record.parent=some (y,id)) :
    ((prices out).get item.record.site).radius =
      max ((prices out).get y).radius ((reduced out).get id).weight := by
  have value := prices_value out found
  rw [parent] at value
  exact congrArg ArmPrice.radius value

private theorem recorded_route_leaves (out : Result) (depth : Nat) :
    ∀ item ∈ items out, item.record.depth = depth →
      ∃ root vertices ids, ReferenceCorridors.pivotBits out root = true ∧
        PaidRoute out root item.record.site vertices ids ((prices out).get item.record.site).radius ∧
        ((prices out).get item.record.site).length = (ids.map fun i => ((reduced out).get i).weight).sum ∧
        ids.length = depth ∧
        ∀ v ∈ vertices, ∃ r : Item out, (ReferenceOwners.recover out).get v = some r ∧ r.record.depth ≤ depth := by
  induction depth using Nat.strong_induction_on with
  | ind depth ih =>
    intro item found rank
    have current : (ReferenceOwners.recover out).get item.record.site = some item :=
      (ReferenceOwners.recovered out _ _).mpr ⟨found,rfl⟩
    rcases trace_kind out found with ⟨parent,atZero,mark⟩ | ⟨prev,used,id,parent,later,adjacent⟩
    · have paid := prices_value out found
      rw [parent] at paid
      refine ⟨item.record.site,[item.record.site],[],mark,?_⟩
      rw [paid,zero]
      refine ⟨.seed,rfl,atZero.symm.trans rank,?_⟩
      intro v here
      obtain rfl := List.mem_singleton.mp here
      exact ⟨item,current,rank.le⟩
    · have lower : prev.record.depth < depth := by omega
      obtain ⟨root,vs,ids,mark,past,sum,length,vertices⟩ :=
        ih prev.record.depth lower prev used rfl
      have paid := prices_value out found
      rw [parent] at paid
      have fresh : item.record.site∉vs := by
        intro member
        obtain ⟨r,read,prior⟩ := vertices _ member
        have equal : r=item := Option.some.inj (read.symm.trans current)
        rw [equal,rank] at prior
        omega
      refine ⟨root,item.record.site::vs,id::ids,mark,?_,?_,by simp only [List.length_cons]; omega,?_⟩
      · rw [paid,extend]
        exact .step past adjacent fresh
      · rw [paid,extend,sum,List.map_cons,List.sum_cons,add_comm]
      · intro v member
        rcases List.mem_cons.mp member with rfl | older
        · exact ⟨item,current,rank.le⟩
        · obtain ⟨r,saved,early⟩ := vertices v older
          exact ⟨r,saved,early.trans lower.le⟩

/-- Read the actual recorded parent arm, with exact summed length and
bottleneck, in original hard-host numbering. -/
theorem recorded_arm (out : Result) (x : Host out) :
    ∃ (item : Item out) (root : Host out) (vertices : List (Host out)) (ids : List (ReducedId out)), (ReferenceOwners.recover out).get x = some item ∧
      ReferenceCorridors.pivotBits out root = true ∧
      PaidRoute out root x vertices ids ((prices out).get x).radius ∧
      ((prices out).get x).length = (ids.map fun i => ((reduced out).get i).weight).sum ∧
      ids.length = item.record.depth := by
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out x
  obtain ⟨found,site⟩ := (ReferenceOwners.recovered out x item).mp read
  obtain ⟨root,vs,ids,pivot,paid,len,depth,_⟩ :=
    recorded_route_leaves out item.record.depth item found rfl
  rw [site] at paid len
  exact ⟨item,root,vs,ids,read,pivot,paid,len,depth⟩

theorem route_edges_paid (out : Result) {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) {id : ReducedId out} (present : id∈ids) :
    ((reduced out).get id).weight ≤ radius := by
  induction route with
  | seed => exact False.elim (List.not_mem_nil present)
  | step _ _ _ ih =>
    rcases List.mem_cons.mp present with rfl | old
    · exact le_max_right _ _
    · exact (ih old).trans (le_max_left _ _)

theorem length_le_depth_radius (out : Result) (x : Host out) :
    ∃ item : Item out, (ReferenceOwners.recover out).get x = some item ∧
      ((prices out).get x).length ≤ item.record.depth * ((prices out).get x).radius := by
  obtain ⟨item,_,_,_,read,_,route,length,depth⟩ := recorded_arm out x
  refine ⟨item,read,?_⟩
  rw [length,← depth]
  exact ReferenceCorridors.trail_length_bound (fun _ h => route_edges_paid out route h)

private theorem paid_step_aux (out : Result) (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out)
    {x y : Host out} {id : ReducedId out} (found : (y,id) ∈ ReferenceOwners.adjacency out x) :
    ∃ i, Incident (OriginalSSSP.Graph (ReferenceRadialAuxiliary.auxiliary out eta d)) i
      (project out x) ((reduced out).get id).weight (project out y) := by
  obtain ⟨edge,kept,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp found
  obtain ⟨original,read,_,ends⟩ := edge
  have same := Option.some.inj read
  subst original
  rcases ends with ⟨l,r⟩ | ⟨l,r⟩
  · have forward := ReferenceRadialAuxiliary.arm_support out eta d (id,false) kept
    change ∃ i, Incident (OriginalSSSP.Graph (ReferenceRadialAuxiliary.auxiliary out eta d)) i
      (project out ((reduced out).get id).left) ((reduced out).get id).weight
      (project out ((reduced out).get id).right) at forward
    rwa [l,r] at forward
  · have back := ReferenceRadialAuxiliary.arm_support out eta d (id,true) kept
    change ∃ i, Incident (OriginalSSSP.Graph (ReferenceRadialAuxiliary.auxiliary out eta d)) i
      (project out ((reduced out).get id).right) ((reduced out).get id).weight
      (project out ((reduced out).get id).left) at back
    rwa [l,r] at back

private theorem paid_aux_route (out : Result) (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out)
    {root x vs ids radius} (route : PaidRoute out root x vs ids radius) :
    OriginalWalk (OriginalSSSP.Graph (ReferenceRadialAuxiliary.auxiliary out eta d))
      (project out root) (project out x) (ids.map fun i => ((reduced out).get i).weight).sum := by
  induction route with
  | seed => exact .nil
  | step _ edge _ ih =>
    obtain ⟨i,move⟩ := paid_step_aux out eta d edge
    simpa only [List.map_cons,List.sum_cons,add_comm] using
      (OriginalOutput.Walk.snoc ih move trivial)

/-- The actual retained owner route upper-bounds the analytical distance
of every host in the real radial auxiliary graph. -/
theorem J_le_length (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (x : Host out) : J out eta positive x ≤ ((prices out).get x).length := by
  obtain ⟨_,root,_,_,_,pivot,route,weight,_⟩ := recorded_arm out x
  have actual := paid_aux_route out eta (ReferenceDetourIndex.price out positive) route
  have asZero : project out root = 0 := by simp [project,pivot]
  rw [asZero,← weight] at actual
  exact (ReferenceRadialAuxiliary.J_exact out eta positive x).2 _ actual

private theorem paid_uncut {out : Result} {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) :
    TruncatedPrim.Walk (tagged out) (ReferenceOwners.uncut out) root x := by
  induction route with
  | seed => exact .nil _
  | @step a b _ _ _ id _ edge _ ih =>
    obtain ⟨⟨row,read,_,ends⟩,kept,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp edge
    have same := Option.some.inj read
    subst row
    apply ih.append (.cons ?_ (.nil _))
    rcases ends with ⟨lo,hi⟩ | ⟨hi,lo⟩
    · exact ⟨(id,false),kept,lo,hi⟩
    · exact ⟨(id,true),kept,lo,hi⟩

theorem recovery_owner (out : Result) {x : Host out} {item : Item out}
    (read : (ReferenceOwners.recover out).get x = some item) :
    ReferenceRadialReplay.owner out x = pivotHost out item.arm.owner := by
  have site := ReferenceOwners.recover_indexed out read
  subst x
  have present : ReferenceOwners.arms out item.record.site = some item.arm := by
    unfold ReferenceOwners.arms
    split
    · rename_i noneAt
      rw [read] at noneAt
      contradiction
    · rename_i hit saved
      have eq := Option.some.inj (saved.symm.trans read)
      subst hit
      rfl
  have exactArm := ReferenceOwnerCoverage.read_arm out item.record.site
  rw [present] at exactArm
  exact congrArg (fun a : ReferenceDetours.Arm out item.record.site => pivotHost out a.owner)
    (Option.some.inj exactArm).symm

/-- The recovered owner radius lower-bounds every exact radial distance,
even though the radial walk can pass through different recovered owners. -/
theorem radius_le_J (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (x : Host out) : ((prices out).get x).radius ≤ J out eta positive x := by
  obtain ⟨item,root,_,_,read,pivot,paid,_,_⟩ := recorded_arm out x
  have actual := (recovery_owner out read).trans
    (ReferenceOwnerRadii.recovered_owner out read pivot (paid_uncut paid))
  obtain ⟨length,walk,leJ⟩ := ReferenceRadialReplay.J_owner out eta positive x
  rw [actual] at walk
  exact (ReferenceArmMinimax.route_radius_le out paid walk).trans leJ

theorem owner_bounds (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (x : Host out) :
    ∃ item : Item out, (ReferenceOwners.recover out).get x = some item ∧
      ((prices out).get x).radius ≤ J out eta positive x ∧
      J out eta positive x ≤ ((prices out).get x).length ∧
      ((prices out).get x).length ≤ item.record.depth * ((prices out).get x).radius := by
  obtain ⟨item,read,maxLength⟩ := length_le_depth_radius out x
  exact ⟨item,read,radius_le_J out eta positive x,J_le_length out eta positive x,maxLength⟩

end UndirectedSSSP.ReferenceRadialArms
