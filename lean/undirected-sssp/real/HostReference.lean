import NativeRoles

/-! The hard-site reference graph from the actual role registrations and the
two exact nearest-mark tables. Support rows retain their original incidence.
Spokes retain an old mark and share the recovered tight forest. -/

noncomputable section

namespace UndirectedSSSP.HostReference

open scoped NNReal
open OriginalOutput (Edge Graph Incident OriginalWalk)
open Hardening (Walk)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k}

local notation "Geometry" => HardeningPipeline.Geometry es p

private abbrev original (es : OriginalMarks.Original n m) :=
  OriginalRows.graph (HardeningPipeline.edges es)

def hardSlots (g : Geometry) : Vector (Option (Fin n)) n :=
  Vector.ofFn fun x => if g.stage.hard.get x then some x else none

abbrev Layout (g : Geometry) := NativeBodies.Dense (hardSlots g)

def layout (g : Geometry) : Layout g := NativeBodies.dense (hardSlots g)

abbrev Vertex {g : Geometry} (index : Layout g) := Fin index.size

def site {g : Geometry} (index : Layout g) (i : Vertex index) : Fin n :=
  index.roots.get i

private theorem hard_slots_get (g : Geometry) (x : Fin n) :
    (hardSlots g).get x = if g.stage.hard.get x then some x else none :=
  Vector.getElem_ofFn x.isLt

theorem site_hard {g : Geometry} (index : Layout g) (i : Vertex index) :
    g.stage.hard.get (site index i)=true := by
  obtain ⟨x,hx⟩ := index.occupied i
  have slot := (index.maps x (site index i)).mpr ⟨i,hx,rfl⟩
  rw [hard_slots_get] at slot
  by_cases hard : g.stage.hard.get x=true
  · have same : x=site index i := by simpa [hard] using slot
    rwa [←same]
  · simp [hard] at slot

private theorem numbered {g : Geometry} (index : Layout g) (x : Fin n) (hard : g.stage.hard.get x=true) :
    ∃ i, index.owner.get x=some i ∧ site index i=x :=
  (index.maps x x).mp (by simp [hard_slots_get,hard])

/-- A hard host is read from the already built dense owner vector. -/
def address {g : Geometry} (index : Layout g) (x : Fin n) (hard : g.stage.hard.get x=true) : Vertex index :=
  (index.owner.get x).get (by obtain ⟨_,hi,_⟩ := numbered index x hard; simp [hi])

@[simp] theorem site_address {g : Geometry} (index : Layout g) (x : Fin n) (hard : g.stage.hard.get x=true) :
    site index (address index x hard)=x := by
  obtain ⟨i,hi,there⟩ := numbered index x hard
  have read : address index x hard = i := Option.get_of_eq_some _ hi
  exact (congrArg (site index) read).trans there

theorem address_site {g : Geometry} (index : Layout g) (i : Vertex index) :
    address index (site index i) (site_hard index i) = i :=
  index.unique (site_address index _ _)

private theorem original_arc (es : OriginalMarks.Original n m) (x y : Fin n) (w : ℝ≥0) :
    OriginalMarks.Arc es x w y ↔ ∃ id, Incident (original es) id x w y := by
  constructor
  · rintro ⟨id,cost,ends⟩
    refine ⟨id,(HardeningPipeline.edges es).get id,rfl,?_,?_⟩
    · simpa using cost
    · simpa using ends.imp (fun h => h) And.symm
  · rintro ⟨id,e,he,cost,ends⟩
    cases Option.some.inj he
    refine ⟨id,?_,?_⟩
    · simpa using cost
    · simpa using ends.imp (fun h => h) And.symm

private theorem original_walk (es : OriginalMarks.Original n m) (x y : Fin n) (w : ℝ≥0) :
    Walk (OriginalMarks.Arc es) x y w ↔ OriginalWalk (original es) x y w := by
  constructor
  · intro route
    induction route with
    | nil => exact .nil
    | snoc _ arc ih =>
      obtain ⟨_,edge⟩ := (original_arc es _ _ _).mp arc
      exact .snoc ih edge trivial
  · intro route
    induction route with
    | nil => exact .nil
    | snoc _ arc _ ih => exact .snoc ih ((original_arc es _ _ _).mpr ⟨_,arc⟩)

theorem reverse_walk {I : Type*} {graph : Graph I ℝ≥0 (Fin m)} {x y : I} {w : ℝ≥0}
    (route : OriginalWalk graph x y w) : OriginalWalk graph y x w := by
  induction route with
  | nil => exact .nil
  | @snoc x y a weight id _ edge _ ih =>
    have step : OriginalWalk graph y x (0+weight) := .snoc .nil edge.reverse trivial
    rw [zero_add] at step
    simpa only [add_comm weight a] using step.append ih

/-- One shared tight pass to recover attaining old marks from exact old
labels, before hardening introduced any of the additional hosts. -/
def oldHosts (g : Geometry) : Vector (Option (Fin n)) n :=
  HardHosts.table (HardeningPipeline.edges es) g.stage.old.label (OriginalMarks.selected p)

theorem old_host_exact (g : Geometry) (x : Fin n) :
    ∃ mark, (oldHosts g).get x=some mark ∧ OriginalMarks.selected p mark=true ∧
      OriginalWalk (original es) x mark (g.stage.old.label x) := by
  have nearest : HardHosts.NearestLabels (HardeningPipeline.edges es) g.stage.old.label (OriginalMarks.selected p) := by
    constructor
    · intro v
      obtain ⟨⟨h,hm,w⟩,_⟩ := g.stage.old.exact v
      exact ⟨h,hm,reverse_walk ((original_walk es _ _ _).mp w)⟩
    · intro h v w marked route
      exact (g.stage.old.exact v).2 h w marked ((original_walk es _ _ _).mpr (reverse_walk route))
  obtain ⟨h,lookup,marked,route⟩ := HardHosts.table_exact (HardeningPipeline.edges es)
    g.stage.old.label (OriginalMarks.selected p) nearest (@le_antisymm ℝ≥0 _) x
  exact ⟨h,lookup,marked,reverse_walk route⟩

inductive Origin (es : OriginalMarks.Original n m) where
  | support (op : NativeRoles.Operation (HardeningPipeline.edges es))
  | oldSpoke (host target : Fin n)

structure Row {g : Geometry} (index : Layout g) where
  left : Vertex index
  right : Vertex index
  price : ℝ≥0
  origin : Origin es
  nonloop : left≠right
  lifts : OriginalWalk (original es) (site index left) (site index right) price

def Row.edge {g : Geometry} {index : Layout g} (row : Row index) : Edge (Vertex index) ℝ≥0 :=
  ⟨row.left,row.right,row.price⟩

theorem Row.lifts_back {g : Geometry} {index : Layout g} (row : Row index) :
    OriginalWalk (original es) (site index row.right) (site index row.left) row.price :=
  reverse_walk row.lifts

/-- The original endpoints and incidence ID are retained with the host
connection. The physical walk follows the two new-mark arms and the
original edge in their original directions. -/
def support {g : Geometry} (index : Layout g) (cache : NativeRoles.Table n g.bodyCount)
    (actual : cache=NativeRoles.table g) (op : NativeRoles.Operation (HardeningPipeline.edges es)) :
    Option (Row index) := by
  let x := cache.get op.tail.site
  let y := cache.get op.head.site
  have hx : g.stage.hard.get x.host=true ∧ OriginalWalk (original es) x.host op.tail.site x.radius := by
    simpa only [x,actual] using NativeRoles.host_sound g op.tail.site
  have hy : g.stage.hard.get y.host=true ∧ OriginalWalk (original es) y.host op.head.site y.radius := by
    simpa only [y,actual] using NativeRoles.host_sound g op.head.site
  exact if same : x.host=y.host then none else
    some ⟨address index x.host hx.1,address index y.host hy.1,
      x.radius+((HardeningPipeline.edges es).get op.id).weight+y.radius,.support op,
      fun eq => same (by simpa only [site_address] using congrArg (site index) eq),by
        simp only [site_address]
        exact (OriginalOutput.Walk.snoc hx.2 op.original trivial).append (reverse_walk hy.2)⟩

theorem support_self_filtered {g : Geometry} (index : Layout g) (cache : NativeRoles.Table n g.bodyCount)
    (actual : cache=NativeRoles.table g) (op : NativeRoles.Operation (HardeningPipeline.edges es))
    (same : (cache.get op.tail.site).host=(cache.get op.head.site).host) :
    support index cache actual op=none := by
  simp only [support,dite_eq_left same]

theorem support_present {g : Geometry} (index : Layout g) (cache : NativeRoles.Table n g.bodyCount)
    (actual : cache=NativeRoles.table g) (op : NativeRoles.Operation (HardeningPipeline.edges es))
    (different : (cache.get op.tail.site).host≠(cache.get op.head.site).host) :
    let x := cache.get op.tail.site
    let y := cache.get op.head.site
    ∃ row, support index cache actual op=some row ∧ row.origin=.support op ∧
      site index row.left=x.host ∧ site index row.right=y.host ∧
      row.price=x.radius+((HardeningPipeline.edges es).get op.id).weight+y.radius := by
  simp only [support,dite_eq_right different]
  refine ⟨_,rfl,rfl,?_,?_,rfl⟩ <;> simp only [site_address]

def oldTarget (cache : Vector (Option (Fin n)) n) (x : Fin n) : Fin n := (cache.get x).getD x

theorem old_target_exact (g : Geometry) (cache : Vector (Option (Fin n)) n) (actual : cache=oldHosts g)
    (x : Fin n) : OriginalMarks.selected p (oldTarget cache x)=true ∧
      OriginalWalk (original es) x (oldTarget cache x) (g.stage.old.label x) := by
  subst cache
  obtain ⟨target,hit,mark,path⟩ := old_host_exact g x
  simpa only [oldTarget,hit,Option.getD_some] using And.intro mark path

/-- Old marks are already in the hard set of the actual hardening run. -/
theorem geometry_old_hard (p : OriginalMarks.Prepared es s k) (positive : ∀ i, 0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) (x : Fin n)
    (mark : OriginalMarks.selected p x=true) :
    (HardeningPipeline.geometry p positive hk d hd G A multiplier scale).stage.hard.get x=true := by
  let run := HardeningPipeline.run p positive hk d hd G A multiplier
  have flags := (HardeningPipeline.run_exact p positive hk d hd G A multiplier 0).1 x
  exact flags.mpr ⟨NativeGrouping.number run.old.label x,.refl,.inl ⟨x,rfl,mark⟩⟩

/-- Insert the attained old-mark route unless the marked target is already
the given hard vertex. Such a zero-length spoke is represented by no edge. -/
def spoke {g : Geometry} (index : Layout g) (cache : Vector (Option (Fin n)) n) (actual : cache=oldHosts g)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true) (h : Vertex index) :
    Option (Row index) := by
  let host := site index h
  let target := oldTarget cache host
  have exactSpoke := old_target_exact g cache actual host
  let oldId := address index target (included target exactSpoke.1)
  exact if same : host=target then none else
    some ⟨h,oldId,g.stage.old.label host,.oldSpoke host target,
      fun eq => same (by simpa only [oldId,site_address] using congrArg (site index) eq),by
        simpa only [oldId,site_address] using exactSpoke.2⟩

theorem spoke_present {g : Geometry} (index : Layout g) (cache : Vector (Option (Fin n)) n)
    (actual : cache=oldHosts g) (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (h : Vertex index) (different : site index h≠oldTarget cache (site index h)) :
    ∃ row, spoke index cache actual included h=some row ∧ row.left=h ∧
      site index row.right=oldTarget cache (site index h) ∧ row.price=g.stage.old.label (site index h) := by
  simp only [spoke,dite_eq_right different]
  refine ⟨_,rfl,rfl,?_,rfl⟩
  simp only [site_address]

structure Reference (g : Geometry) where
  index : Layout g
  supports : List (Row index)
  spokes : List (Row index)

def Reference.rows {g : Geometry} (out : Reference g) : List (Row out.index) :=
  out.supports ++ out.spokes

def Reference.entries {g : Geometry} (out : Reference g) : Vector (Row out.index) out.rows.length :=
  ⟨out.rows.toArray,by simp⟩

def Reference.edges {g : Geometry} (out : Reference g) : OriginalRows.Input out.index.size out.rows.length ℝ≥0 :=
  out.entries.map Row.edge

def Reference.graph {g : Geometry} (out : Reference g) : Graph (Vertex out.index) ℝ≥0 (Fin out.rows.length) :=
  OriginalRows.graph out.edges

/-- Fuse inputs from the real role compiler with the attained old-mark
spokes. The dense hard layout and both per-site caches are shared. -/
def compile (g : Geometry) (factor : ℝ≥0)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true) : Reference g :=
  let index := layout g
  let cache := NativeRoles.table g
  let ops := NativeRoles.operations (HardeningPipeline.edges es) cache factor
  let old := oldHosts g
  ⟨index,ops.filterMap (support index cache rfl),
    (List.finRange index.size).filterMap (spoke index old rfl included)⟩

theorem compile_size (g : Geometry) (factor : ℝ≥0)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true) :
    (compile g factor included).rows.length≤64*m+n := by
  unfold Reference.rows compile
  rw [List.length_append]
  apply Nat.add_le_add
  · exact (List.length_filterMap_le _ _).trans (NativeRoles.operations_size _ _)
  · exact (List.length_filterMap_le _ _).trans (List.length_finRange.trans_le (layout g).size_le)

/-- Each different-host operation is represented by a separate row, even
when it shares its host pair and price with other original incidences. -/
theorem compile_support (g : Geometry) (factor : ℝ≥0)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (op : NativeRoles.Operation (HardeningPipeline.edges es))
    (registered : op ∈ NativeRoles.operations (HardeningPipeline.edges es) (NativeRoles.table g) factor)
    (different : ((NativeRoles.table g).get op.tail.site).host≠((NativeRoles.table g).get op.head.site).host) :
    ∃ row ∈ (compile g factor included).supports, row.origin=.support op ∧
      row.price=g.stage.radii.label op.tail.site+((HardeningPipeline.edges es).get op.id).weight+
        g.stage.radii.label op.head.site := by
  obtain ⟨row,hit,source,_,_,price⟩ := support_present (layout g) (NativeRoles.table g) rfl op different
  refine ⟨row,List.mem_filterMap.mpr ⟨op,registered,hit⟩,source,?_⟩
  simpa only [NativeRoles.table_read] using price

/-- The original input's hardening pass supplies the inclusion of old marks.
No extra host, old-spoke, or incidence witnesses are required as inputs. -/
def fromGeometry (p : OriginalMarks.Prepared es s k) (positive : ∀ i, 0<(es i).cost)
    (hk : 0<k) (d : Nat) (hd : 0<d) (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) (factor : ℝ≥0) :
    Reference (HardeningPipeline.geometry p positive hk d hd G A multiplier scale) :=
  compile _ factor (fun x mark => geometry_old_hard p positive hk d hd G A multiplier scale x mark)

theorem Reference.edge_at {g : Geometry} (out : Reference g) (i : Fin out.rows.length) :
    out.edges.get i=(out.entries.get i).edge := Vector.getElem_map Row.edge i.isLt

private theorem edge_read {g : Geometry} (out : Reference g) (i : Fin out.rows.length) :
    out.graph i=some (out.entries.get i).edge := congrArg some (out.edge_at i)

theorem Reference.nonloop {g : Geometry} (out : Reference g) (i : Fin out.rows.length) :
    (out.edges.get i).left≠(out.edges.get i).right := by
  rw [out.edge_at]
  exact (out.entries.get i).nonloop

private theorem nontrivial_walk_positive (es : OriginalMarks.Original n m) (positive : ∀ i, 0<(es i).cost)
    {x y : Fin n} {w : ℝ≥0} (route : OriginalWalk (original es) x y w) (different : x≠y) : 0<w := by
  cases route with
  | nil => exact (different rfl).elim
  | @snoc u v a weight id prior edge _ =>
    obtain ⟨row,hit,cost,_⟩ := edge
    have read : (HardeningPipeline.edges es).get id=row := Option.some.inj hit
    have step : 0<weight := by
      rw [←cost,←read]
      simpa using positive id
    exact add_pos_of_nonneg_of_pos zero_le step

theorem Reference.positive {g : Geometry} (out : Reference g) (positive : ∀ i, 0<(es i).cost)
    (i : Fin out.rows.length) : 0<(out.edges.get i).weight := by
  rw [out.edge_at]
  let row := out.entries.get i
  exact nontrivial_walk_positive es positive row.lifts (fun same => row.nonloop (out.index.unique same))

/-- All (undirected) directions in the packed reference graph lift with the
same price to real original-ID walks. -/
theorem lift_incident {g : Geometry} (out : Reference g) {i : Fin out.rows.length}
    {x y : Vertex out.index} {w : ℝ≥0} (edge : Incident out.graph i x w y) :
    OriginalWalk (original es) (site out.index x) (site out.index y) w := by
  obtain ⟨e,got,cost,ways⟩ := edge
  let row := out.entries.get i
  have eq : row.edge=e := Option.some.inj ((edge_read out i).symm.trans got)
  cases eq
  change row.price=w at cost
  subst w
  rcases ways with ⟨first,second⟩ | ⟨first,second⟩
  · exact first ▸ second ▸ row.lifts
  · exact first ▸ second ▸ row.lifts_back

theorem lift_walk {g : Geometry} (out : Reference g) {x y : Vertex out.index} {w : ℝ≥0}
    (route : OriginalWalk out.graph x y w) :
    OriginalWalk (original es) (site out.index x) (site out.index y) w := by
  induction route with
  | nil => exact .nil
  | snoc _ edge _ ih => exact ih.append (lift_incident out edge)

theorem row_in_graph {g : Geometry} (out : Reference g) {row : Row out.index} (member : row ∈ out.rows) :
    ∃ i, Incident out.graph i row.left row.price row.right := by
  obtain ⟨ordinal,within,read⟩ := List.mem_iff_getElem.mp member
  let i : Fin out.rows.length := ⟨ordinal,within⟩
  have value : out.entries.get i=row := by simpa [Reference.entries,Vector.get,i] using read
  refine ⟨i,row.edge,?_,rfl,.inl ⟨rfl,rfl⟩⟩
  rw [edge_read,value]

/-- The packed incidence lists carry both reference orientations and the
index of the row holding its original operation or old spoke. -/
def Reference.adjacency {g : Geometry} (out : Reference g) : OriginalRows.Adj out.index.size out.rows.length :=
  OriginalRows.build out.edges

theorem adjacency_incident {g : Geometry} (out : Reference g) (x y : Vertex out.index) (i : Fin out.rows.length) :
    (y,i) ∈ out.adjacency.get x ↔ Incident out.graph i (x : Vertex out.index) (out.entries.get i).price y := by
  have price : (out.edges.get i).weight=(out.entries.get i).price :=
    congrArg Edge.weight (out.edge_at i)
  rw [←price]
  exact OriginalRows.incidence out.edges x y i

/-- The computed reference preserves exactly the nearest-old-mark price at
every hard site. Same-site old targets use the empty path. -/
theorem nearest_old (g : Geometry) (factor : ℝ≥0)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (h : Vertex (layout g)) :
    let out := compile g factor included
    let old := g.stage.old.label (site out.index h)
    (∃ q, OriginalMarks.selected p (site out.index q)=true ∧ OriginalWalk out.graph h q old) ∧
      (∀ q w, OriginalMarks.selected p (site out.index q)=true → OriginalWalk out.graph h q w → old≤w) := by
  let out := compile g factor included
  let u := g.stage.old.label (site out.index h)
  let cache := oldHosts g
  let target := oldTarget cache (site out.index h)
  have found := old_target_exact g cache rfl (site out.index h)
  refine ⟨?_,?_⟩
  · by_cases same : site out.index h=target
    · have oldMark : OriginalMarks.selected p (site out.index h)=true := same ▸ found.1
      have zero : u=0 := le_antisymm ((g.stage.old.exact _).2 _ _ oldMark .nil) zero_le
      refine ⟨h,oldMark,?_⟩
      change OriginalWalk out.graph h h u
      rw [zero]
      exact .nil
    · obtain ⟨row,picked,start,finish,cost⟩ := spoke_present out.index cache rfl included h same
      have held : row ∈ out.rows := by
        apply List.mem_append.mpr
        exact .inr (List.mem_filterMap.mpr ⟨h,List.mem_finRange _,picked⟩)
      obtain ⟨i,one⟩ := row_in_graph out held
      have arrived : OriginalWalk out.graph row.left row.right row.price := by
        have route : OriginalWalk out.graph row.left row.right (0+row.price) := .snoc .nil one trivial
        simpa only [zero_add] using route
      exact ⟨row.right,finish ▸ found.1,cost ▸ start ▸ arrived⟩
  · intro q w mark route
    exact (g.stage.old.exact _).2 _ _ mark ((original_walk es _ _ _).mpr (lift_walk out route))

end UndirectedSSSP.HostReference
