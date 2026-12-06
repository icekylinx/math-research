import NativeLargeCorridors
import NativePositivePlanning

/-! Recover one actual pivot and the physical cost of its retained arm
per vertex of the large local instance. The marked quotient retains
original planning row IDs. Both pivot ordinals and physical arm records
are direct-address arrays reused by all original edge requests. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeOwners
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open ReferenceFineMetrics (Entry Trail)
open OriginalOutput (OriginalWalk)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j)

abbrev Pivot := Fin p.selection.pivots.length

def sites : Vector (Fin n) p.selection.pivots.length := ⟨p.selection.pivots.toArray,by simp⟩
theorem at_site (i : Pivot p) : (sites p).get i=p.selection.pivots.get i := by simp [sites,Vector.get]
def positions :=
  let names := sites p
  NativeMergePointers.scatter (List.ofFn (fun i : Pivot p => (names.get i,i)))

theorem address (i : Pivot p) : (positions p).get ((sites p).get i)=some i := by
  have unique : p.selection.pivots.Nodup := by rw [p.sealed]; exact ReferencePivots.nodes_nodup ..
  apply NativeMergePointers.scatter_read
  · exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro k found
    obtain ⟨t,ordered⟩ := List.mem_ofFn.mp found
    obtain ⟨same,rfl⟩ := Prod.mk.inj ordered
    rw [at_site,at_site] at same
    exact unique.get_inj_iff.mp same

theorem present {x : Fin n} (hit : p.marked.get x=true) : ∃i : Pivot p,(sites p).get i=x ∧ (positions p).get x=some i := by
  obtain ⟨l,h,r⟩ := List.mem_iff_getElem.mp ((NativeLargePivots.marked p x).mp hit)
  let i : Pivot p := ⟨l,h⟩
  have eq : (sites p).get i=x := (at_site p i).trans r
  exact ⟨i,eq,eq ▸ address p i⟩

def kept := (ReferenceMarkedForest.first es p.marked.get s conn).kept

theorem raw (x : Fin n) :
    ∃data,(ReferenceFineMetrics.table es (kept p) p.marked.get).get x=some data ∧ data.item.record.site=x ∧
      ∃vs ids,Trail es (kept p) p.marked.get data vs ids ∧ vs.Nodup := by
  obtain ⟨data,read⟩ := ReferenceFineMetrics.table_complete es (kept p) p.marked.get
    (ReferenceMarkedForest.first_reaches_mark es p.marked.get s (NativeLargePivots.source p) conn) x
  exact ⟨data,read,(ReferenceFineMetrics.table_read read).2⟩

structure Arm (p : Stage es conn s j) (v : Fin n) where
  owner : Pivot p
  cost : ℝ≥0
  bottleneck : ℝ≥0
  physical : OriginalWalk (OriginalSSSP.Graph es) ((sites p).get owner) v cost

def arms : (v : Fin n) → Arm p v :=
  let names := positions p
  let records := ReferenceFineMetrics.table es (kept p) p.marked.get
  fun v => by
    have actual := raw p v
    have has : (records.get v).isSome := by obtain ⟨_,r,_⟩ := actual; simp [records,r]
    let record := (records.get v).get has
    have read : records.get v=some record := (Option.some_get has).symm
    have facts : p.marked.get record.item.host=true ∧ OriginalWalk (OriginalSSSP.Graph es) record.item.host v record.length := by
      obtain ⟨_,site,_,_,path,_⟩ := ReferenceFineMetrics.table_read read
      exact ⟨path.marked,site ▸ path.walk⟩
    have which := present p facts.1
    have known : (names.get record.item.host).isSome := by obtain ⟨_,_,r⟩ := which; simp [names,r]
    let owner := (names.get record.item.host).get known
    have atOwner : (sites p).get owner=record.item.host := by
      obtain ⟨k,same,atK⟩ := which
      rw [show owner=k from Option.get_of_mem known atK,same]
    exact ⟨owner,record.length,record.radius,atOwner.symm ▸ facts.2⟩

theorem attained (v : Fin n) : OriginalWalk (OriginalSSSP.Graph es)
    ((sites p).get (arms p v).owner) v (arms p v).cost := (arms p v).physical

theorem first_subset (i : Fin m) (listed : i∈kept p) : i∈p.mst.tree.ids := by
  let net := OriginalLocal.tagged es
  have all (x : Fin n) : TruncatedPrim.Walk net p.mst.tree.ids p.mst.tree.root x :=
    ReferenceOwnerCoverage.named_span p.mst.valid (p.mst.allSites ▸ Finset.mem_univ x)
  have reverse {a b} (walk : TruncatedPrim.Walk net p.mst.tree.ids a b) : TruncatedPrim.Walk net p.mst.tree.ids b a := by
    apply Kruskal.reverse_path _ walk
    rintro u v ⟨⟨i,dir⟩,mem,rfl,rfl⟩
    exact ⟨(i,!dir),mem,by cases dir <;> rfl,by cases dir <;> rfl⟩
  have into := ForestCuts.fixed net p.mst.tree.ids (fun i hin =>
    (HandledPrimMST.exact_forest net conn i).mp (ReferenceOwnerRadii.named_in_selected p.mst.valid hin))
    (fun x => (reverse (all (net.edge x).x)).append (all (net.edge x).y)) i
  apply into.mpr
  obtain ⟨part,d,reading,cross,least⟩ := TruncatedPrim.lift_cut net (ReferenceMarkedForest.initialNumber p.marked.get s)
    ((ReferenceMarkedForest.first es p.marked.get s conn).witnessed i listed)
  exact reading ▸ TruncatedPrim.safe_minimum net part d cross least

end UndirectedSSSP.NativeLargeOwners
