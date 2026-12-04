import NativeSubatomGateGeometry
import ReferenceShadows

/-! Reverse the actual recovered owner discovery and index its parent IDs.
Each inherited shadow price is attached to the original numbered arm,
whose cost is bounded by the cached bottleneck of its child. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomShadowParents
open scoped NNReal
open OriginalSSSP (Edges)
open NativeLocalFastOwners (marked ids)
open TruncatedPrim (Connected)
open Discovery (Record)
open NativeSubatomGateGeometry (radius)
open ReferenceFineMetrics (Entry Trail)
open ReferenceShadows (ParentIndex)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
set_option quotPrecheck false
local notation "rows" => ReferenceFineMetrics.trace es (ids es conn s) (marked es conn s)
local notation "srcAdj" => ReferenceMarkedForest.selectedRows es (ids es conn s) (marked es conn s)
local notation "seeds" => (HardHosts.seeds (marked es conn s)).map HardHosts.Item.record

def records := (ReferenceFineMetrics.trace es (ids es conn s) (marked es conn s)).map (fun e => e.item.record)

theorem discovery : records es conn s=Discovery.run srcAdj Finset.univ seeds := by
  change (rows).map (HardHosts.Item.record ∘ Entry.item)=_
  rw [←List.map_map,ReferenceFineMetrics.trace_projects,ReferenceMarkedForest.recovery_projects]

theorem unique : ((records es conn s).map Record.site).Nodup := by
  rw [discovery]
  exact Discovery.unique ..

private theorem discoveryOrder {v e : Nat} (adj : Fin v→List (Fin v×Fin e))
    (U : Finset (Fin v)) (todo : List (Record (Fin v) (Fin e)))
    (ready : ∀p∈todo,∀x i,p.parent=some (x,i) → x∉U) :
    let rs := Discovery.run adj U todo
    (∀p∈rs,∀i,p.parent≠some (p.site,i)) ∧ rs.Pairwise (fun p q => ∀i,p.parent≠some (q.site,i)) := by
  induction U,todo using Discovery.run.induct adj with
  | case1 => simp [Discovery.run]
  | case2 U p ps fresh ih =>
    have cert := ih (by
      intro r h x i parent
      rcases List.mem_append.mp h with new|old
      · obtain ⟨⟨y,id⟩,_,rfl⟩ := List.mem_map.mp new
        have eq : p.site=x := congrArg Prod.fst (Option.some.inj parent)
        exact eq ▸ Finset.notMem_erase p.site U
      · exact fun h => ready r (List.mem_cons_of_mem _ old) x i parent (Finset.mem_of_mem_erase h))
    simp only [Discovery.run,dite_eq_left fresh,List.mem_cons,List.pairwise_cons]
    refine ⟨?_,?_,cert.2⟩
    · intro r h
      rcases h with rfl|later
      · exact fun i edge => ready _ List.mem_cons_self _ i edge fresh
      · exact cert.1 r later
    · intro r h i edge
      have inside := Discovery.fresh adj _ _ r.site (List.mem_map.mpr ⟨r,h,rfl⟩)
      exact ready p List.mem_cons_self r.site i edge (Finset.mem_of_mem_erase inside)
  | case3 U p ps stale ih =>
    rw [Discovery.run,dite_eq_right stale]
    exact ih (fun r h => ready r (List.mem_cons_of_mem _ h))

theorem order :
    (∀p∈records es conn s,∀i,p.parent≠some (p.site,i)) ∧
    (records es conn s).Pairwise (fun p q => ∀i,p.parent≠some (q.site,i)) := by
  rw [discovery]
  apply discoveryOrder
  intro r member x i edge
  obtain ⟨item,used,rfl⟩ := List.mem_map.mp member
  obtain ⟨pos,_,rfl⟩ := List.mem_map.mp used
  contradiction

def index : ParentIndex n m := ReferenceShadows.fromRecords (records es conn s)
  (unique es conn s) (order es conn s).1 (order es conn s).2

theorem stored (x y : Fin n) (i : Fin m) :
    (index es conn s).parents.get x=some (y,i) ↔
      ∃r∈rows,r.item.record.site=x ∧ r.item.record.parent=some (y,i) := by
  rw [index,ReferenceShadows.fromRecords_edge]
  constructor
  · rintro ⟨row,found,at_,parent⟩
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp found
    exact ⟨r,h,at_,parent⟩
  · rintro ⟨r,h,at_,parent⟩
    exact ⟨_,List.mem_map.mpr ⟨r,h,rfl⟩,at_,parent⟩

theorem arm (x y : Fin n) (i : Fin m) (par : (index es conn s).parents.get x=some (y,i)) :
    LocalArms.Uses es x i y ∧ (es.get i).weight≤radius es conn s x ∧ radius es conn s y≤radius es conn s x := by
  obtain ⟨r,found,site,parent⟩ := (stored es conn s x y i).mp par
  obtain ⟨vs,ds,trail,_⟩ := ReferenceFineMetrics.trace_metrics es _ _ found
  obtain ⟨written,wrote⟩ := ReferenceFineMetrics.table_complete es _ _ (NativeLocalFastOwners.reaches es conn s) x
  have saved := ReferenceFineMetrics.table_read wrote
  have uniqueE : ((rows).map (fun e => e.item.record.site)).Nodup := by
    simpa only [records,List.map_map,Function.comp_def] using unique es conn s
  have same : r=written := List.inj_on_of_nodup_map uniqueE found saved.1 (site.trans saved.2.1.symm)
  have exactEntry : (NativeLocalFastOwners.records es conn s).get x=written := by
    unfold NativeLocalFastOwners.records
    rw [show ((ReferenceFineMetrics.table es (ids es conn s) (marked es conn s)).map _).get x=_ from Vector.getElem_map _ x.isLt]
    rw [show (ReferenceFineMetrics.table es (ids es conn s) (marked es conn s))[x.val]=some written from wrote]
    rfl
  have cached : r.radius=radius es conn s x := by rw [same,←exactEntry];exact NativeLocalFastOwners.radius es conn s x
  have bound : LocalArms.Uses es x i y ∧ (es.get i).weight≤r.radius := by
    cases trail with
    | root => contradiction
    | @step p _ _ z id _ incident _ _ =>
      have eq : (p.item.record.site,id)=(y,i) := Option.some.inj parent
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨site ▸ incident.reverse,le_max_right ..⟩
  have covers : OwnerForest.Covers es (NativeLocalEntrance.keep es conn).get := by
    rw [NativeLocalEntrance.keep_exact];exact OriginalLocal.covered es
  have other := LocalAdmission.edge_level (OwnerForest.minimal covers (NativeLocalPivots.bits es conn s).get) bound.1.reverse
  have high := bound.2.trans_eq cached
  have yn : radius es conn s y≤max (es.get i).weight (radius es conn s x) := by exact_mod_cast other
  exact ⟨bound.1,high,yn.trans (max_le high le_rfl)⟩

end UndirectedSSSP.NativeSubatomShadowParents
