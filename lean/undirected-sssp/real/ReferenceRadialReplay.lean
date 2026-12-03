import ReferenceRadialAuxiliary
import ReferenceOwnerRadii

/-! Lift exact radial auxiliary routes to actual reference walks from
the particular recovered owner of each host. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialReplay

open scoped NNReal
open OriginalOutput (OriginalWalk Incident IsDistance Edge)
open ReferenceDetours (Host pivotHost)
open ReferenceRadialAuxiliary (ReducedId project projectRow select compile armRows)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included
private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)

def owner (out : Result) (x : Host out) : Host out :=
  pivotHost out (ReferenceOwnerCoverage.arm out x).owner

private theorem owner_read (out : Result) {x : Host out} {item : ReferenceOwners.Item out}
    (read : (ReferenceOwners.recover out).get x = some item) :
    owner out x = pivotHost out item.arm.owner := by
  have position := ReferenceOwners.recover_indexed out read
  subst x
  have same := ReferenceOwnerCoverage.read_arm out item.record.site
  have known : ReferenceOwners.arms out item.record.site = some item.arm := by
    unfold ReferenceOwners.arms
    split
    · rename_i empty
      rw [read] at empty
      contradiction
    · rename_i r found
      have eq := Option.some.inj (found.symm.trans read)
      subst r
      rfl
  rw [known] at same
  exact congrArg (fun a : ReferenceDetours.Arm out item.record.site => pivotHost out a.owner)
    (Option.some.inj same).symm

private theorem owner_pivot (out : Result) (x : Host out) :
    ReferenceCorridors.pivotBits out (owner out x) = true :=
  (ReferenceCorridors.pivot_at out _).mpr
    ((ReferenceDetours.pivot_host_site out _).symm ▸ ReferenceDetours.pivot_mem out _)

private theorem reached_owner (out : Result) {x v : Host out}
    (pivot : ReferenceCorridors.pivotBits out v = true)
    (route : TruncatedPrim.Walk (tagged out) (ReferenceOwners.uncut out) v x) :
    owner out x = v := by
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out x
  exact (owner_read out read).trans (ReferenceOwnerRadii.recovered_owner out read pivot route)

private theorem owner_route {out : Result} {root x vs ids radius}
    (route : ReferenceOwners.PaidRoute out root x vs ids radius) :
    TruncatedPrim.Walk (tagged out) (ReferenceOwners.uncut out) root x := by
  induction route with
  | seed => exact .nil _
  | @step x y _ _ _ i _ edge _ ih =>
    have ⟨physical,kept,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp edge
    obtain ⟨row,read,_,ends⟩ := physical
    have actual := Option.some.inj read
    subst row
    apply ih.append (.cons ?_ (.nil _))
    rcases ends with ⟨lo,hi⟩ | ⟨hi,lo⟩
    · exact ⟨(i,false),kept,lo,hi⟩
    · exact ⟨(i,true),kept,lo,hi⟩

private theorem reachable_from_owner (out : Result) (x : Host out) :
    TruncatedPrim.Walk (tagged out) (ReferenceOwners.uncut out) (owner out x) x := by
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out x
  obtain ⟨vs,ids,paid⟩ := ReferenceOwners.recovered_paid_route out read
  rw [owner_read out read]
  exact owner_route paid

private theorem arm_same_owner (out : Result) (i : ReducedId out) (kept : i ∈ ReferenceOwners.uncut out) :
    owner out ((reduced out).get i).left = owner out ((reduced out).get i).right := by
  let row := (reduced out).get i
  have side := reachable_from_owner out row.left
  have extension : TruncatedPrim.Walk (tagged out) (ReferenceOwners.uncut out) row.left row.right :=
    .cons ⟨(i,false),kept,rfl,rfl⟩ (.nil _)
  exact (reached_owner out (owner_pivot out row.left) (side.append extension)).symm

def Paid (out : Result) (x y : Host out) (cost : ℝ≥0) : Prop :=
  ∃ row detour, OriginalWalk out.reference.graph x y row ∧
    OriginalWalk out.reference.graph (owner out y) (owner out x) detour ∧ row + detour ≤ cost

private theorem Paid.reverse {out : Result} {x y : Host out} {cost : ℝ≥0} (paid : Paid out x y cost) :
    Paid out y x cost := by
  obtain ⟨r,d,left,right,bound⟩ := paid
  exact ⟨r,d,HostReference.reverse_walk left,HostReference.reverse_walk right,bound⟩

private theorem radial_paid (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (j : Fin (select out eta (ReferenceDetourIndex.price out positive)).count) :
    let row := (select out eta (ReferenceDetourIndex.price out positive)).rows.get j
    Paid out row.left row.right row.weight := by
  let d := ReferenceDetourIndex.price out positive
  let selected := select out eta d
  let full := out.reference.edges.get (selected.ids.get j)
  have same := ReferenceRadialAuxiliary.selected_read out eta d j
  obtain ⟨physical,detourCost,detour,paid⟩ := ReferenceRadialAuxiliary.selected_physical out eta positive j
  change Paid out (selected.rows.get j).left (selected.rows.get j).right (selected.rows.get j).weight
  rw [same]
  exact ⟨full.weight,detourCost,physical,HostReference.reverse_walk detour,
    (congrArg Edge.weight same) ▸ paid⟩

private theorem arm_paid (out : Result) (j : Fin (ReferenceOwners.uncut out).length) :
    let row := (armRows out).get j
    Paid out row.left row.right row.weight := by
  let edge := (ReferenceOwners.uncut out)[j.val]
  let full := ReferenceCorridors.fullId out edge
  have row : (armRows out).get j = (reduced out).get edge := by
    unfold armRows
    rw [show (_ : Vector (Edge (Host out) ℝ≥0) (ReferenceOwners.uncut out).length).get j = _
      from Vector.getElem_map _ j.isLt]
    rfl
  have same : owner out ((reduced out).get edge).left = owner out ((reduced out).get edge).right :=
    arm_same_owner out edge (List.getElem_mem j.isLt)
  dsimp only
  rw [row]
  refine ⟨((reduced out).get edge).weight,0,?_,?_,by simp⟩
  · simpa only [reduced,HostReferencePairs.reduced_row,full,ReferenceCorridors.fullId] using ReferenceDetours.row_walk out full
  · rw [same]
    exact .nil

private theorem edge_paid (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (id : Fin ((select out eta (ReferenceDetourIndex.price out positive)).count +
      (ReferenceOwners.uncut out).length)) :
    ∃ row, (compile out eta positive).get id = projectRow out row ∧
      Paid out row.left row.right row.weight := by
  let d := ReferenceDetourIndex.price out positive
  let length := (select out eta d).count
  by_cases inside : id.val < length
  · let j : Fin length := ⟨id.val,inside⟩
    have eq : j.castAdd (ReferenceOwners.uncut out).length = id := Fin.ext rfl
    exact ⟨_, eq ▸ ReferenceRadialAuxiliary.auxiliary_radial_row out eta d j,
      radial_paid out eta positive j⟩
  · have starts : length ≤ id.val := Nat.le_of_not_lt inside
    let j : Fin (ReferenceOwners.uncut out).length := ⟨id.val-length,by
      have bound : id.val < length + (ReferenceOwners.uncut out).length := id.isLt
      omega⟩
    have eq : j.natAdd length = id := Fin.ext (Nat.add_sub_of_le starts)
    exact ⟨_, eq ▸ ReferenceRadialAuxiliary.auxiliary_arm_row out eta d j,arm_paid out j⟩

private theorem replay_incidence (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {id : Fin ((select out eta (ReferenceDetourIndex.price out positive)).count +
      (ReferenceOwners.uncut out).length)} {x y cost}
    (edge : Incident (OriginalSSSP.Graph (compile out eta positive)) id x cost y) :
    ∃ u v, project out u=x ∧ project out v=y ∧ Paid out u v cost := by
  obtain ⟨row,actual,paid⟩ := edge_paid out eta positive id
  obtain ⟨stored,read,price,orientation⟩ := edge
  have same : stored = projectRow out row := (Option.some.inj read).symm.trans actual
  subst stored
  subst cost
  rcases orientation with ⟨src,dst⟩ | ⟨dst,src⟩
  · exact ⟨row.left,row.right,src,dst,paid⟩
  · exact ⟨row.right,row.left,src,dst,paid.reverse⟩

private theorem project_ne_zero (out : Result) (x : Host out)
    (notPivot : ReferenceCorridors.pivotBits out x ≠ true) : project out x ≠ 0 := by
  simp [project,notPivot]

private theorem project_unique (out : Result) {x y : Host out}
    (notPivot : ReferenceCorridors.pivotBits out y ≠ true) (same : project out x = project out y) : x = y := by
  have notPivotX : ReferenceCorridors.pivotBits out x ≠ true := by
    intro pivot
    have root : project out x = 0 := by simp [project,pivot]
    exact project_ne_zero out y notPivot (same.symm.trans root)
  have eq : x.succ = y.succ := by simpa only [project,ite_eq_right notPivotX,ite_eq_right notPivot] using same
  exact Fin.ext (Nat.succ.inj (congrArg Fin.val eq))

private theorem at_pivot (out : Result) (x : Host out) (mark : ReferenceCorridors.pivotBits out x = true) :
    owner out x = x := reached_owner out mark (.nil _)

private theorem pivot_zero (out : Result) (v : Host out)
    (mark : ReferenceCorridors.pivotBits out v = true) :
    OriginalWalk out.reference.graph (owner out v) v 0 := by
  rw [at_pivot out v mark]
  exact .nil

set_option maxHeartbeats 1000000 in
/-- Any actual auxiliary walk from the identified root bounds a reference
walk from that host's particular recovered owner. Crossing radial rows pay
the detour back to the preceding owner before continuing the physical walk. -/
theorem lift_walk (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {x : Fin (out.reference.index.size+1)} {cost : ℝ≥0}
    (route : OriginalWalk (OriginalSSSP.Graph (compile out eta positive)) 0 x cost) :
    ∀ v : Host out, project out v=x →
      ∃ length, OriginalWalk out.reference.graph (owner out v) v length ∧ length ≤ cost := by
  induction route with
  | nil =>
    intro v here
    have mark : ReferenceCorridors.pivotBits out v = true := by
      by_contra no
      exact project_ne_zero out v no here
    exact ⟨0,pivot_zero out v mark,le_rfl⟩
  | @snoc x y prev weight id prior edge _ ih =>
    intro v here
    by_cases mark : ReferenceCorridors.pivotBits out v = true
    · exact ⟨0,pivot_zero out v mark,zero_le⟩
    obtain ⟨a,z,source,dest,paid⟩ := replay_incidence out eta positive (id := id) edge
    have same : z=v := project_unique out mark (dest.trans here.symm)
    subst z
    obtain ⟨earlier,held,bounded⟩ := ih a source
    obtain ⟨step,changeOwner,physical,rewind,spent⟩ := paid
    refine ⟨changeOwner + earlier + step,(rewind.append held).append physical,?_⟩
    calc
      changeOwner + earlier + step = earlier + (step + changeOwner) := by ac_rfl
      _ ≤ prev + weight := add_le_add bounded spent

/-- The exact analytical radial coordinate pays a physical original
reference route to the actual owner. -/
theorem J_owner (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) (v : Host out) :
    ∃ length, OriginalWalk out.reference.graph (owner out v) v length ∧
      length ≤ ReferenceRadialAuxiliary.J out eta positive v :=
  lift_walk out eta positive (ReferenceRadialAuxiliary.J_exact out eta positive v).1 v rfl

/-- Expanding the retained reference-row certificates gives a walk on the
original graph at the same paid price. -/
theorem J_original (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) (v : Host out) :
    ∃ length, OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es))
      (HostReference.site out.reference.index (owner out v)) (HostReference.site out.reference.index v) length ∧
      length ≤ ReferenceRadialAuxiliary.J out eta positive v := by
  obtain ⟨length,route,cost⟩ := J_owner out eta positive v
  exact ⟨length,HostReference.lift_walk out.reference route,cost⟩

end UndirectedSSSP.ReferenceRadialReplay
