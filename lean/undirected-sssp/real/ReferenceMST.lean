import HostReference
import HandledPrimMST
import MSTCutReplacement
import NativeGrid

/-! Connectedness and the deterministic handled-heap spanning tree of the
actual hard reference graph. Projecting an original path collapses its
same-host steps and retains the original operation ID on every crossing. -/
noncomputable section

namespace UndirectedSSSP.ReferenceMST

open scoped NNReal
open HostReference (Layout Vertex Reference site layout)
open OriginalOutput (Incident OriginalWalk)
open TruncatedPrim (Connected)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k}

local notation "Geometry" => HardeningPipeline.Geometry es p

private theorem directed_exists {b : Nat} (edges : NativeRoles.Edges n m) (cache : NativeRoles.Table n b)
    (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y) :
    ∃ op ∈ NativeRoles.directed edges cache factor i x y inc, op.tail.site=x ∧ op.head.site=y := by
  unfold NativeRoles.directed
  split
  · refine ⟨NativeRoles.attach edges i x y inc ⟨.entry,.passive⟩ ⟨.receipt,.write .receipt⟩,?_,rfl,rfl⟩
    exact List.mem_append_left _ List.mem_cons_self
  · cases fromHard : (cache.get x).hard <;> cases toHard : (cache.get y).hard <;>
      simp only [NativeRoles.externalSources,fromHard,ite_true,ite_false,Bool.false_eq_true]
    · exact ⟨NativeRoles.attach edges i x y inc ⟨.late,.direct ⟨x,.late⟩⟩ ⟨.entry,.write .receipt⟩,
        List.mem_cons_self,rfl,rfl⟩
    · exact ⟨NativeRoles.attach edges i x y inc ⟨.late,.direct ⟨x,.late⟩⟩ ⟨.hard,.write .direct⟩,
        List.mem_cons_self,rfl,rfl⟩
    · exact ⟨NativeRoles.attach edges i x y inc ⟨.hard,.direct ⟨x,.hard⟩⟩ ⟨.entry,.write .receipt⟩,
        List.mem_cons_self,rfl,rfl⟩
    · exact ⟨NativeRoles.attach edges i x y inc ⟨.hard,.direct ⟨x,.hard⟩⟩ ⟨.hard,.write .direct⟩,
        List.mem_cons_self,rfl,rfl⟩

private theorem operation_for_dart {b : Nat} (cache : NativeRoles.Table n b) (factor : ℝ≥0)
    (dart : TruncatedPrim.Dart m) :
    ∃ op ∈ NativeRoles.operations (HardeningPipeline.edges es) cache factor,
      op.tail.site=TruncatedPrim.tail (TruncatedPrim.tagged es) dart ∧
      op.head.site=TruncatedPrim.head (TruncatedPrim.tagged es) dart := by
  obtain ⟨i,bit⟩ := dart
  let edges := HardeningPipeline.edges es
  let e := edges.get i
  have forward : Incident (OriginalRows.graph edges) i e.left e.weight e.right :=
    ⟨e,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  cases bit with
  | false =>
    obtain ⟨op,here,src,dst⟩ := directed_exists edges cache factor i e.left e.right forward
    refine ⟨op,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_append_left _ here⟩,?_,?_⟩
    · simpa [TruncatedPrim.tail,TruncatedPrim.tagged,e,edges] using src
    · simpa [TruncatedPrim.head,TruncatedPrim.tagged,e,edges] using dst
  | true =>
    obtain ⟨op,here,src,dst⟩ := directed_exists edges cache factor i e.right e.left forward.reverse
    refine ⟨op,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_append_right _ here⟩,?_,?_⟩
    · simpa [TruncatedPrim.tail,TruncatedPrim.tagged,e,edges] using src
    · simpa [TruncatedPrim.head,TruncatedPrim.tagged,e,edges] using dst

/-- Fixed reference IDs remain the tie-breakers in the actual heap MST. -/
def tagged {g : Geometry} (out : Reference g) :=
  TruncatedPrim.tagged (NativeGrid.record out.edges)

def host (g : Geometry) (x : Fin n) : Vertex (layout g) :=
  HostReference.address (layout g) ((NativeRoles.table g).get x).host (NativeRoles.host_sound g x).1

@[simp] theorem host_site (g : Geometry) (x : Fin n) :
    site (layout g) (host g x)=((NativeRoles.table g).get x).host :=
  HostReference.site_address _ _ _

private theorem positive_walk (positive : ∀ i, 0<(es i).cost)
    {x y : Fin n} {w : ℝ≥0} (route : OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) x y w)
    (different : x≠y) : 0<w := by
  cases route with
  | nil => exact (different rfl).elim
  | @snoc u v cost w i _ edge _ =>
    obtain ⟨e,hit,price,_⟩ := edge
    have record : (HardeningPipeline.edges es).get i=e := Option.some.inj hit
    have lt : 0<w := by rw [←price,←record]; simpa using positive i
    exact add_pos_of_nonneg_of_pos zero_le lt

/-- A hard site has zero new-mark radius, so its attained hard host is
itself on positive input. -/
theorem host_fixed (g : Geometry) (positive : ∀ i, 0<(es i).cost) (h : Vertex (layout g)) :
    host g (site (layout g) h)=h := by
  let x := site (layout g) h
  have hard := HostReference.site_hard (layout g) h
  have radius : g.stage.radii.label x=0 := le_antisymm ((g.stage.radii.exact x).2 x 0 hard .nil) zero_le
  have route := (NativeRoles.host_sound g x).2
  have radiusEq : ((NativeRoles.table g).get x).radius = 0 := by rw [NativeRoles.table_read]; exact radius
  apply (layout g).unique
  change site (layout g) (host g x)=x
  rw [host_site]
  by_contra unlike
  have impossible := positive_walk positive route unlike
  rw [radiusEq] at impossible
  exact (lt_irrefl 0) impossible

private theorem incident_step {b d : Nat} (edges : OriginalRows.Input b d ℝ≥0) {x y : Fin b}
    {i : Fin d} {w : ℝ≥0} (arc : Incident (OriginalRows.graph edges) i x w y) :
    TruncatedPrim.arc (TruncatedPrim.tagged (NativeGrid.record edges)) (List.finRange d) x y := by
  obtain ⟨edge,hit,_,ends⟩ := arc
  cases Option.some.inj hit
  rcases ends with ⟨left,right⟩ | ⟨left,right⟩
  · exact ⟨(i,false),List.mem_finRange i,left,right⟩
  · exact ⟨(i,true),List.mem_finRange i,right,left⟩

private theorem links_operation (g : Geometry) (factor : ℝ≥0)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (op : NativeRoles.Operation (HardeningPipeline.edges es))
    (registered : op ∈ NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor) :
    let out := HostReference.compile g factor included
    TruncatedPrim.Walk (tagged out) (List.finRange out.rows.length) (host g op.tail.site) (host g op.head.site) := by
  let out := HostReference.compile g factor included
  let cache := NativeRoles.table g
  change TruncatedPrim.Walk (tagged out) (List.finRange out.rows.length) (host g op.tail.site) (host g op.head.site)
  by_cases same : (cache.get op.tail.site).host=(cache.get op.head.site).host
  · have eq : host g op.tail.site=host g op.head.site := by
      apply (layout g).unique
      change site (layout g) (host g op.tail.site)=site (layout g) (host g op.head.site)
      simpa only [host_site] using same
    rw [eq]
    exact .nil _
  · obtain ⟨row,picked,_,left,right,_⟩ := HostReference.support_present out.index cache rfl op same
    have belongs : row ∈ out.rows := List.mem_append.mpr
      (.inl (List.mem_filterMap.mpr ⟨op,registered,picked⟩))
    obtain ⟨i,edge⟩ := HostReference.row_in_graph out belongs
    have src : host g op.tail.site=row.left := by
      apply out.index.unique
      change site (layout g) (host g op.tail.site)=site out.index row.left
      simpa only [host_site] using left.symm
    have dst : host g op.head.site=row.right := by
      apply out.index.unique
      change site (layout g) (host g op.head.site)=site out.index row.right
      simpa only [host_site] using right.symm
    rw [src,dst]
    exact .cons (incident_step out.edges edge) (.nil _)

theorem project_walk (g : Geometry) (factor : ℝ≥0)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    {ids : List (Fin m)} {x y : Fin n} (path : TruncatedPrim.Walk (TruncatedPrim.tagged es) ids x y) :
    let out := HostReference.compile g factor included
    TruncatedPrim.Walk (tagged out) (List.finRange out.rows.length) (host g x) (host g y) := by
  induction path with
  | nil => exact .nil _
  | cons arc _ ih =>
    obtain ⟨d,_,src,dst⟩ := arc
    obtain ⟨op,registered,hx,hy⟩ := operation_for_dart (NativeRoles.table g) factor d
    have first := links_operation g factor included op registered
    rw [hx,hy,src,dst] at first
    exact first.append ih

private theorem connected_of_walks {n m : Nat} {W : Type*} (g : TruncatedPrim.Graph n m W)
    (spans : ∀ x y, TruncatedPrim.Walk g (List.finRange m) x y) : Connected g := by
  intro S nonempty proper
  obtain ⟨x,hx⟩ := nonempty
  have outside : ∃ y, y∉S := by
    by_contra! h
    exact proper (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨y,hy⟩ := outside
  obtain ⟨u,v,inside,excluded,⟨dart,_,start,finish⟩⟩ :=
    Kruskal.path_crosses (s := fun t => decide (t∈S)) (spans x y) (by simp [hx]) (by simp [hy])
  exact ⟨dart,start ▸ (of_decide_eq_true inside),finish ▸ (of_decide_eq_false excluded)⟩

/-- The computed host graph is connected when the original packed component
is connected. There is no independent reference-connectivity assumption. -/
theorem connected (g : Geometry) (factor : ℝ≥0) (positive : ∀ i, 0<(es i).cost)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (originalConnected : Connected (TruncatedPrim.tagged es)) :
    Connected (tagged (HostReference.compile g factor included)) := by
  let out := HostReference.compile g factor included
  apply connected_of_walks
  intro x y
  have original := HandledPrimMST.spanning (TruncatedPrim.tagged es) originalConnected
    (site out.index x) (site out.index y)
  have lifted := project_walk g factor included original
  change TruncatedPrim.Walk (tagged out) _ (host g (site (layout g) x)) (host g (site (layout g) y)) at lifted
  rw [host_fixed g positive x,host_fixed g positive y] at lifted
  exact lifted

/-- Run the actual four handled passes and root their selected reference IDs. -/
def rooted (g : Geometry) (factor : ℝ≥0) (positive : ∀ i, 0<(es i).cost)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (originalConnected : Connected (TruncatedPrim.tagged es)) (source : Vertex (layout g)) :=
  HandledPrimMST.rooted (tagged (HostReference.compile g factor included))
    (connected g factor positive included originalConnected) source

/-- Every original reference row has a bottleneck replacement through the
selected reference MST IDs. This uses the cut witnesses of the executed
heap passes and preserves the edge-ID tie-break. -/
theorem replacement (g : Geometry) (factor : ℝ≥0) (positive : ∀ i, 0<(es i).cost)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (originalConnected : Connected (TruncatedPrim.tagged es))
    (input : Fin (HostReference.compile g factor included).rows.length) :
    let graph := tagged (HostReference.compile g factor included)
    let tree := HandledPrimMST.four graph (connected g factor positive included originalConnected)
    MSTCutReplacement.Reach graph
      (tree.kept.toFinset.filter (fun i => (graph.edge i).cost≤(graph.edge input).cost))
      (graph.edge input).x (graph.edge input).y := by
  let graph := tagged (HostReference.compile g factor included)
  let conn := connected g factor positive included originalConnected
  let tree := HandledPrimMST.four graph conn
  apply MSTCutReplacement.replacement
  · intro i kept
    exact tree.witnessed i (List.mem_toFinset.mp kept)
  · exact (HandledPrimMST.spanning graph conn _ _).mono
      (fun ⟨d,keep,src,dst⟩ => ⟨d,List.mem_toFinset.mpr keep,src,dst⟩)

end UndirectedSSSP.ReferenceMST
