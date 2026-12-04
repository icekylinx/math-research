import ReferenceGateRadii
import ReferenceOwnerDepth
import ReferenceRadialNamed

/-! A genuine owner-crossing dictionary request is at most (2h+1) times
its actual reference support. This supplies the lower side of each first
macro family's price window without assuming a path or a named bound. -/
noncomputable section
namespace UndirectedSSSP.ReferenceMacroSpread
open scoped NNReal
open ReferenceDetours (Host FullId pivotHost)
open ReferenceGateRadii (owner radius)
open ReferenceOwnerRadii (route_ids route_walk)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
local notation "Result" => ReferencePivots.Result g included

theorem arm_bound (out : Result) (positive : ∀ i,0<(es i).cost) (x : Host out) :
    (ReferenceOwnerCoverage.arm out x).length≤(ReferencePivots.cap n:ℝ≥0)*radius out x := by
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out x
  have site := ReferenceOwners.recover_indexed out read
  subst x
  have present : ReferenceOwners.arms out item.record.site=some item.arm := by
    unfold ReferenceOwners.arms
    split
    · rename_i absent
      rw [read] at absent
      contradiction
    · rename_i other known
      have same := Option.some.inj (known.symm.trans read)
      subst other
      rfl
  have same : ReferenceOwnerCoverage.arm out item.record.site=item.arm :=
    Option.some.inj ((ReferenceOwnerCoverage.read_arm out _).symm.trans present)
  obtain ⟨vs,ids,_,path⟩ := ReferenceGateRadii.recorded out item.record.site
  have own := ReferenceRadialArms.recovery_owner out read
  change owner out item.record.site=pivotHost out item.arm.owner at own
  rw [own] at path
  have bound := ReferenceOwnerRadii.recovered_radius_le out read (route_ids path)
    (fun i mem => ReferenceRadialArms.route_edges_paid out path mem) (route_walk path)
  rw [same]
  exact (ReferenceOwnerDepth.recovered_bounds out positive read).2.trans
    (mul_le_mul_of_nonneg_left bound zero_le)

theorem pivot_injective (out : Result) : Function.Injective (pivotHost out) := by
  intro a b same
  have physical := congrArg (HostReference.site out.reference.index) same
  rw [ReferenceDetours.pivot_host_site,ReferenceDetours.pivot_host_site] at physical
  have distinct : out.selection.pivots.Nodup := by
    rw [out.selection_exact]
    exact ReferencePivots.nodes_nodup _ _
  exact Fin.ext (distinct.getElem_inj_iff.mp physical)

private theorem add_arms {h w l r : ℝ≥0} (a : l≤h*w) (b : r≤h*w) :
    l+w+r≤(2*h+1)*w := by
  calc
    _ ≤ h*w+w+h*w := add_le_add (add_le_add a (le_refl w)) b
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem job_bound (out : Result) (positive : ∀ i,0<(es i).cost)
    (j : Fin (ReferenceOwners.compileDetours out positive).count) :
    let b := ReferenceOwners.compileDetours out positive
    let r := b.jobs.get j
    (b.keys.edges.get j).weight≤(2*(ReferencePivots.cap n:ℝ≥0)+1)*(out.reference.edges.get r.id).weight := by
  let b := ReferenceOwners.compileDetours out positive
  let r := b.jobs.get j
  obtain ⟨left,right⟩ := ReferenceDetourIndex.indexed_request out positive j
  have different : owner out (out.reference.edges.get r.id).left≠owner out (out.reference.edges.get r.id).right := by
    intro same
    apply r.distinct
    change pivotHost out (ReferenceOwnerCoverage.arm out (out.reference.edges.get r.id).left).owner=
      pivotHost out (ReferenceOwnerCoverage.arm out (out.reference.edges.get r.id).right).owner at same
    rw [←left,←right] at same
    exact pivot_injective out same
  obtain ⟨lo,hi⟩ := ReferenceGateRadii.changed (ReferenceGateRadii.full out r.id le_rfl) (.inl different)
  have l := (arm_bound out positive (out.reference.edges.get r.id).left).trans
    (mul_le_mul_of_nonneg_left lo zero_le)
  have u := (arm_bound out positive (out.reference.edges.get r.id).right).trans
    (mul_le_mul_of_nonneg_left hi zero_le)
  change (b.keys.edges.get j).weight≤_
  rw [b.exactRow]
  change r.left.length+(out.reference.edges.get r.id).weight+r.right.length≤_
  rw [left,right]
  exact add_arms l u

theorem detour_bound (out : Result) (positive : ∀ i,0<(es i).cost)
    (j : Fin (ReferenceOwners.compileDetours out positive).count) :
    let b := ReferenceOwners.compileDetours out positive
    ReferenceDetours.detour b j≤ReferenceDetours.multiplier b *
      ((2*(ReferencePivots.cap n:ℝ≥0)+1)*(out.reference.edges.get (b.jobs.get j).id).weight) := by
  let b := ReferenceOwners.compileDetours out positive
  exact mul_le_mul_of_nonneg_left ((CoarseDictionary.name_spec b.keys j).2.2.trans (job_bound out positive j)) zero_le

theorem original_bound (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost)
    (id : Fin m) {x y : Fin n} {w : ℝ≥0}
    (inc : OriginalOutput.Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y) :
    let b := ReferenceOwners.compileDetours out positive
    (ReferenceDetourLedger.detours b).get id≤ReferenceDetours.multiplier b *
      ((2*(ReferencePivots.cap n:ℝ≥0)+1)*NativeRadialEnvelope.distance (NativeRoles.table g) x y w) := by
  let b := ReferenceOwners.compileDetours out positive
  cases found : (ReferenceDetourLedger.originalKey b).get id with
  | none =>
    have zero : (ReferenceDetourLedger.detours b).get id=0 := by
      rw [show (ReferenceDetourLedger.detours b).get id=_ from Vector.getElem_ofFn id.isLt,found]
      rfl
    change (ReferenceDetourLedger.detours b).get id≤_
    rw [zero]
    exact zero_le
  | some j =>
    obtain ⟨op,tagged,opId⟩ := ReferenceDetourLedger.original_origin b id found
    have support := (ReferenceRadialNamed.matched_support out factor literal id inc (b.jobs.get j).id tagged opId).2
    have estimate := detour_bound out positive j
    change (ReferenceDetourLedger.detours b).get id≤_
    rw [ReferenceDetourLedger.detour_read b id found]
    exact support ▸ estimate

end UndirectedSSSP.ReferenceMacroSpread
