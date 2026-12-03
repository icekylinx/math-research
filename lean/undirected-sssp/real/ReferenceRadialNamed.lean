import ReferenceDetourLedger
import ReferenceRadialAuxiliary

/-! Give the radial auxiliary graph and numbered original incidences a
common cutoff. A selected original-edge job points to its unique full
reference row. Parallel rows retain their individual support prices. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialNamed

open scoped NNReal
open OriginalOutput (Incident)
open ReferenceDetours (Host FullId Batch)
open NativeRadialEnvelope (Parameters distance)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private theorem registered_id (out : Result) (arms : ReferenceDetours.Arms out) (i : FullId out)
    {row} (read : ReferenceDetours.register out arms i=some row) : row.id=i := by
  unfold ReferenceDetours.register at read
  split at read <;> try contradiction
  split at read <;> try contradiction
  exact (congrArg ReferenceDetours.Request.id (Option.some.inj read)).symm

private theorem request_ids (out : Result) (arms : ReferenceDetours.Arms out) :
    ((ReferenceDetours.requests out arms).map (fun r => r.id)).Nodup := by
  have logged : (fun i => (ReferenceDetours.register out arms i).map ReferenceDetours.Request.id) =
      Option.guard (fun i => (ReferenceDetours.register out arms i).isSome) := by
    funext i
    cases read : ReferenceDetours.register out arms i with
    | none => simp [read,Option.guard]
    | some row => simp [read,Option.guard,registered_id out arms i read]
  rw [ReferenceDetours.requests,List.map_filterMap,logged,List.filterMap_eq_filter]
  exact (List.nodup_finRange _).filter _

theorem jobs_injective (out : Result) (positive : ∀ i,0<(es i).cost) :
    Function.Injective (fun i : Fin (ReferenceOwners.compileDetours out positive).count =>
      ((ReferenceOwners.compileDetours out positive).jobs.get i).id) := by
  intro i j equal
  let ids := (ReferenceDetours.requests out (ReferenceOwners.arms out)).map ReferenceDetours.Request.id
  have nd : ids.Nodup := request_ids _ _
  have il : i.val<ids.length := by dsimp only [ids]; rw [List.length_map]; exact i.isLt
  have jl : j.val<ids.length := by dsimp only [ids]; rw [List.length_map]; exact j.isLt
  have belongs : ids[i.val]'il=ids[j.val]'jl := by
    simp only [ids,List.getElem_map]
    exact equal
  exact Fin.ext (nd.getElem_inj_iff.mp belongs)

/-- Both numerical tables read the same scaled dictionary value for this
particular full row. The actual filtered request bank has unique full IDs. -/
theorem full_job_price (out : Result) (positive : ∀ i,0<(es i).cost)
    (j : Fin (ReferenceOwners.compileDetours out positive).count) :
    let batch := ReferenceOwners.compileDetours out positive
    (ReferenceDetourIndex.price out positive).get (batch.jobs.get j).id=ReferenceDetours.detour batch j := by
  intro batch
  let id := (batch.jobs.get j).id
  have available := (ReferenceDetourIndex.index_present batch id).mpr ⟨j,rfl⟩
  obtain ⟨slot,read⟩ := Option.isSome_iff_exists.mp available
  have same : slot=j := jobs_injective out positive (ReferenceDetourIndex.index_key batch id slot read)
  subst slot
  have visible : (ReferenceDetourIndex.price out positive).get id=
      (((ReferenceDetourIndex.index batch).get id).map (ReferenceDetours.detour batch)).getD 0 :=
    Vector.getElem_map _ id.isLt
  rw [visible,read]
  rfl

/-- The hard reference address of a native site is the address of its
attained physical host. -/
def slot (out : Result) : Fin n → Host out :=
  let cache := NativeRoles.table g
  fun x => HostReference.address out.reference.index (cache.get x).host (NativeRoles.host_sound g x).1

theorem slot_site (out : Result) (x : Fin n) :
    HostReference.site out.reference.index (slot out x)=((NativeRoles.table g).get x).host :=
  HostReference.site_address _ _ (NativeRoles.host_sound g x).1

/-- Preserve the checked auxiliary price at every actual physical hard
host. All uses below look up only physical hard hosts. -/
def physicalJ (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) : Fin n → ℝ≥0 :=
  let read := ReferenceRadialAuxiliary.J out eta positive
  fun x => if hard : g.stage.hard.get x=true then read (HostReference.address out.reference.index x hard) else 0

theorem physicalJ_site (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (h : Host out) :
    physicalJ out eta positive (HostReference.site out.reference.index h)=ReferenceRadialAuxiliary.J out eta positive h := by
  simp only [physicalJ,dite_eq_left (HostReference.site_hard out.reference.index h)]
  exact congrArg (ReferenceRadialAuxiliary.J out eta positive) (HostReference.address_site out.reference.index h)

theorem physicalJ_host (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (x : Fin n) :
    physicalJ out eta positive ((NativeRoles.table g).get x).host=ReferenceRadialAuxiliary.J out eta positive (slot out x) :=
  (slot_site out x) ▸ physicalJ_site out eta positive (slot out x)

/-- Use the actual cheapest admitted row to obtain the literal support
plus detour bound. -/
theorem auxiliary_exact_cap (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost)
    (i : FullId out) (yes : ReferenceRadialAuxiliary.Eligible out eta (ReferenceDetourIndex.price out positive) i) :
    let edge := out.reference.edges.get i
    let J := ReferenceRadialAuxiliary.J out eta positive
    let cost := edge.weight+(ReferenceDetourIndex.price out positive).get i
    J edge.right≤J edge.left+cost ∧ J edge.left≤J edge.right+cost := by
  let d := ReferenceDetourIndex.price out positive
  let e := out.reference.edges.get i
  obtain ⟨j,ends,cheap⟩ := ReferenceRadialAuxiliary.selected_covers out eta d i yes
  let row := (ReferenceRadialAuxiliary.select out eta d).rows.get j
  have incidence : Incident (OriginalSSSP.Graph (ReferenceRadialAuxiliary.compile out eta positive))
      (j.castAdd (ReferenceOwners.uncut out).length)
      (ReferenceRadialAuxiliary.project out e.left) row.weight
      (ReferenceRadialAuxiliary.project out e.right) := by
    refine ⟨ReferenceRadialAuxiliary.projectRow out row,
      congrArg some (ReferenceRadialAuxiliary.auxiliary_radial_row out eta d j),rfl,?_⟩
    rcases ends with ⟨first,last⟩ | ⟨last,first⟩
    · exact .inl ⟨congrArg (ReferenceRadialAuxiliary.project out) first,
        congrArg (ReferenceRadialAuxiliary.project out) last⟩
    · exact .inr ⟨congrArg (ReferenceRadialAuxiliary.project out) last,
        congrArg (ReferenceRadialAuxiliary.project out) first⟩
  have left := ReferenceRadialAuxiliary.J_exact out eta positive e.left
  have right := ReferenceRadialAuxiliary.J_exact out eta positive e.right
  exact ⟨(right.2 _ (.snoc left.1 incidence trivial)).trans (add_le_add le_rfl cheap),
    (left.2 _ (.snoc right.1 incidence.reverse trivial)).trans (add_le_add le_rfl cheap)⟩

private theorem same_pivot_index (out : Result) {a b : Host out}
    (equal : ReferenceDetourLedger.owner out (HostReference.site out.reference.index a)=
      ReferenceDetourLedger.owner out (HostReference.site out.reference.index b)) :
    (ReferenceOwnerCoverage.arm out a).owner=(ReferenceOwnerCoverage.arm out b).owner := by
  rw [ReferenceDetourLedger.owner_hard,ReferenceDetourLedger.owner_hard] at equal
  have nd : out.selection.pivots.Nodup := by
    rw [out.selection_exact]
    exact ReferencePivots.nodes_nodup _ _
  exact Fin.ext (nd.getElem_inj_iff.mp equal)

private theorem matched_support (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included)
    (id : Fin m) {x y : Fin n} {w : ℝ≥0}
    (inc : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (q : FullId out) {op} (tagged : (out.reference.entries.get q).origin=.support op) (opId : op.id=id) :
    let edge := out.reference.edges.get q
    ((edge.left=slot out x ∧ edge.right=slot out y) ∨
      (edge.left=slot out y ∧ edge.right=slot out x)) ∧ edge.weight=distance (NativeRoles.table g) x y w := by
  let edge := out.reference.edges.get q
  obtain ⟨left,right,price⟩ := ReferenceDetourLedger.support_data_of_ref out.reference factor included same q tagged
  have actual : ((HardeningPipeline.edges es).get id).weight = w := by
    obtain ⟨row,known,weight,_⟩ := inc
    exact (congrArg OriginalOutput.Edge.weight (Option.some.inj known)).trans weight
  have source := op.original
  rw [opId] at source price
  rw [actual] at price
  rcases ReferenceDetourLedger.same_numbered_endpoints _ id inc source with ⟨src,dst⟩ | ⟨src,dst⟩
  · simp only [src,dst] at left right price
    exact ⟨.inl ⟨out.reference.index.unique (left.trans (slot_site out x).symm),
      out.reference.index.unique (right.trans (slot_site out y).symm)⟩,price⟩
  · simp only [src,dst] at left right price
    refine ⟨.inr ⟨out.reference.index.unique (left.trans (slot_site out y).symm),
      out.reference.index.unique (right.trans (slot_site out x).symm)⟩,?_⟩
    rw [price,distance]
    ac_rfl

/-- A numbered original incidence with different hosts has a literal full
reference row of its own support and exactly its stored native detour.
Selection of the original ID's job can be made before the cutoff. -/
theorem original_row (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included)
    (positive : ∀ i,0<(es i).cost) (id : Fin m) {x y : Fin n} {w : ℝ≥0}
    (inc : Incident (OriginalRows.graph (HardeningPipeline.edges es)) id x w y)
    (different : ((NativeRoles.table g).get x).host≠((NativeRoles.table g).get y).host) :
    ∃ q : FullId out,
      let edge := out.reference.edges.get q
      ((edge.left=slot out x ∧ edge.right=slot out y) ∨
        (edge.left=slot out y ∧ edge.right=slot out x)) ∧
      edge.weight=distance (NativeRoles.table g) x y w ∧
      (ReferenceDetourIndex.price out positive).get q=
        (ReferenceDetourLedger.detours (ReferenceOwners.compileDetours out positive)).get id := by
  let batch := ReferenceOwners.compileDetours out positive
  by_cases common : ReferenceDetourLedger.owner out ((NativeRoles.table g).get x).host=
      ReferenceDetourLedger.owner out ((NativeRoles.table g).get y).host
  · obtain ⟨q,op,tagged,opId,src,dst⟩ :=
      ReferenceDetourLedger.native_support out.reference factor included same id x y w inc different
    obtain ⟨ends,weight⟩ := matched_support out factor same id inc q tagged opId
    refine ⟨q,ends,weight,?_⟩
    rw [ReferenceDetourLedger.same_owner_zero out factor same positive id inc common]
    apply (ReferenceDetourIndex.price_exact out positive q).1
    apply same_pivot_index out
    rcases ends with ⟨first,last⟩ | ⟨first,last⟩
    · rw [first,last,slot_site,slot_site]
      exact common
    · rw [first,last,slot_site,slot_site]
      exact common.symm
  · obtain ⟨j,found⟩ := ReferenceDetourLedger.differing_owner_registered out factor same positive id inc common
    obtain ⟨op,tagged,opId⟩ := ReferenceDetourLedger.original_origin batch id found
    obtain ⟨ends,weight⟩ := matched_support out factor same id inc (batch.jobs.get j).id tagged opId
    refine ⟨(batch.jobs.get j).id,ends,weight,?_⟩
    rw [full_job_price out positive j,ReferenceDetourLedger.detour_read batch id found]

/-- The named Lipschitz hypothesis used by the wide-peak proof is derived
from the same actual original-ID detour vector that drives the cutoff. -/
theorem native_named (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included)
    (positive : ∀ i,0<(es i).cost) (params : Parameters) :
    RadialWidePeak.Named g params (ReferenceDetourLedger.detours (ReferenceOwners.compileDetours out positive))
      (physicalJ out params.eta positive) := by
  intro id x y w inc cutoff
  let J := physicalJ out params.eta positive
  let batch := ReferenceOwners.compileDetours out positive
  change J ((NativeRoles.table g).get y).host ≤ J ((NativeRoles.table g).get x).host+
    (distance (NativeRoles.table g) x y w+(ReferenceDetourLedger.detours batch).get id)
  by_cases sameHost : ((NativeRoles.table g).get x).host=((NativeRoles.table g).get y).host
  · rw [sameHost]
    exact le_add_right le_rfl
  · obtain ⟨q,ends,weight,shown⟩ := original_row out factor same positive id inc sameHost
    have admitted : ReferenceRadialAuxiliary.Eligible out params.eta (ReferenceDetourIndex.price out positive) q := by
      unfold ReferenceRadialAuxiliary.Eligible
      rwa [weight,shown]
    have pay := auxiliary_exact_cap out params.eta positive q admitted
    change ReferenceRadialAuxiliary.J out params.eta positive (out.reference.edges.get q).right≤
        ReferenceRadialAuxiliary.J out params.eta positive (out.reference.edges.get q).left+
          ((out.reference.edges.get q).weight+(ReferenceDetourIndex.price out positive).get q) ∧
      ReferenceRadialAuxiliary.J out params.eta positive (out.reference.edges.get q).left≤
        ReferenceRadialAuxiliary.J out params.eta positive (out.reference.edges.get q).right+
          ((out.reference.edges.get q).weight+(ReferenceDetourIndex.price out positive).get q) at pay
    rw [weight,shown] at pay
    change physicalJ out params.eta positive ((NativeRoles.table g).get y).host ≤
      physicalJ out params.eta positive ((NativeRoles.table g).get x).host+_
    rw [physicalJ_host,physicalJ_host]
    rcases ends with ⟨left,right⟩ | ⟨left,right⟩
    · rw [left,right] at pay
      exact pay.1
    · rw [left,right] at pay
      exact pay.2

theorem compiled_named (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0)
    (positive : ∀ i,0<(es i).cost) (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (connected : TruncatedPrim.Connected (TruncatedPrim.tagged es)) (params : Parameters) :
    let out := ReferencePivots.compile g factor positive included connected
    RadialWidePeak.Named g params (ReferenceDetourLedger.detours (ReferenceOwners.compileDetours out positive))
      (physicalJ out params.eta positive) :=
  native_named _ factor rfl positive params

end UndirectedSSSP.ReferenceRadialNamed
