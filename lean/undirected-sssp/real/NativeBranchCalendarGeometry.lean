import NativeBareAncestry
import NativeSmallBranchMetrics

/-! Data needed by the dyadic calendar, shared by the fine quotient
and by a fresh rooted small-branch graph. The only inputs beyond the
actual arrays are the numerical MST and tree-parent invariants. -/

noncomputable section
namespace UndirectedSSSP.NativeBranchCalendarGeometry
open scoped NNReal
open LocalArms (Uses)
open ReferenceFineMetrics (Entry Trail)
open Bottleneck (Path)
variable {n m h : Nat}

structure Geometry (n m h : Nat) where
  edges : OriginalSSSP.Edges n m
  source : Fin n
  retained : List (Fin m)
  data : Vector (Entry n m) n
  span : ∀ x, (data.get x).radius≤(data.get x).length ∧ (data.get x).length≤(h:ℝ≥0)*(data.get x).radius
  change : ∀ {x y i}, Uses edges x i y → (data.get x).radius≠(data.get y).radius →
    max (data.get x).radius (data.get y).radius≤(edges.get i).weight
  parent : ∀ x,(data.get x).length≠0 → ∃u,∃i∈retained,Uses edges u i x ∧
    (data.get u).item.record.depth+1=(data.get x).item.record.depth ∧
    (data.get x).length=(data.get u).length+(edges.get i).weight ∧
    (data.get x).radius=max (data.get u).radius (edges.get i).weight

def radius (G : Geometry n m h) (x : Fin n) := (G.data.get x).radius
def length (G : Geometry n m h) (x : Fin n) := (G.data.get x).length

variable (P : NativeSmallBranchInput.Input n m h)
open NativeSmallBranchMetrics (table traced mark)
private theorem parent (x : Fin n) (nonzero : ((table P).get x).length≠0) :
    ∃u,∃i∈P.retained,Uses P.edges u i x ∧
    ((table P).get u).item.record.depth+1=((table P).get x).item.record.depth ∧
    ((table P).get x).length=((table P).get u).length+(P.edges.get i).weight ∧
    ((table P).get x).radius=max ((table P).get u).radius (P.edges.get i).weight := by
  obtain ⟨present,atX,_⟩ := ReferenceFineMetrics.table_read (NativeSmallBranchMetrics.read P x)
  obtain ⟨p,found,i,keep,inc,eq⟩ := (NativeBareAncestry.predecessors _ _ _ _ present).resolve_left nonzero
  let u := p.item.record.site
  obtain ⟨stored,atU,_⟩ := ReferenceFineMetrics.table_read (NativeSmallBranchMetrics.read P u)
  have nd : ((ReferenceFineMetrics.trace P.edges P.retained (mark P)).map (fun e => e.item.record.site)).Nodup := by
    have eq : ((ReferenceFineMetrics.trace P.edges P.retained (mark P)).map (fun e => e.item.record.site))=Discovery.sites (((ReferenceFineMetrics.trace P.edges P.retained (mark P)).map Entry.item).map HardHosts.Item.record) := by simp [Discovery.sites,List.map_map,Function.comp_def]
    rw [eq]
    rw [ReferenceFineMetrics.trace_projects,ReferenceMarkedForest.recovery_projects]
    exact Discovery.unique _ _ _
  have same : (table P).get u=p := List.inj_on_of_nodup_map nd stored found atU
  refine ⟨u,i,keep,atX ▸ inc,?_,?_,?_⟩ <;> rw [same,eq] <;> rfl

private theorem minimax {x : Fin n} {w : ℝ≥0} :
    Path (NativeBarePriceEdges.Link P.edges w) P.source x ↔ ((table P).get x).radius≤w := by
  obtain ⟨loc,src,vs,ds,p,nd⟩ := traced P x
  constructor
  · intro path
    apply p.radius_le
    intro i seen
    obtain ⟨part⟩ := NativeSmallBranchTree.partition P i (p.all_edges seen).1
    let cut : NativeFundamentalPrices.Cut P.edges P.retained i :=
      ⟨part.side,part.separates,fun j held cross => congrArg P.edges.get (part.only j held cross),
        fun j cross => NativeSmallBranchTree.lower P i part (P.minimax j) cross⟩
    have crossing := NativeFundamentalPrices.cut_used p nd cut seen
    rw [src,loc] at crossing
    exact NativeSmallBranchTree.lower P i part (NativeSmallBranchTree.threshold P path) crossing
  · intro bound
    have path {r vs ds} (t : Trail P.edges P.retained (mark P) r vs ds) :
        Path (NativeBarePriceEdges.Link P.edges r.radius) r.item.host r.item.record.site := by
      induction t with
      | root => exact .nil _
      | @step old _ _ x i _ edge _ _ ih =>
        exact (ih.mono (fun ⟨j,inc,h⟩ => ⟨j,inc,h.trans (le_max_left _ _)⟩)).append
          (.cons ⟨i,edge,le_max_right _ _⟩ (.nil _))
    have path' := path p
    rw [src,loc] at path'
    exact path'.mono (fun ⟨j,inc,small⟩ => ⟨j,inc,small.trans bound⟩)

private theorem across {x y : Fin n} {i} (edge : Uses P.edges x i y) :
    ((table P).get y).radius≤max ((table P).get x).radius (P.edges.get i).weight := by
  have path := (minimax P).mpr (le_refl ((table P).get x).radius)
  apply (minimax P).mp
  exact (path.mono (fun ⟨j,inc,low⟩ => ⟨j,inc,low.trans (le_max_left _ _)⟩)).append (.cons ⟨i,edge,le_max_right _ _⟩ (.nil _))

def ofInput : Geometry n m h where
  edges := P.edges
  source := P.source
  retained := P.retained
  data := table P
  span := NativeSmallBranchMetrics.span P
  parent := parent P
  change := by
    intro x y i edge diff
    rcases lt_or_gt_of_ne diff with rise|fall
    · rw [max_eq_right rise.le]
      exact (le_max_iff.mp (across P edge)).resolve_left rise.not_ge
    · rw [max_eq_left fall.le]
      exact (le_max_iff.mp (across P edge.reverse)).resolve_left fall.not_ge

variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)

def ofFine : Geometry (ReferenceFinePhysical.index out eta positive limit nonzero).size
    (ReferenceRadialAuxiliary.compile out eta positive).size (ReferencePivots.cap n) where
  edges := NativeBareMetrics.rows out eta positive limit nonzero
  source := (ReferenceFineScales.fine out eta positive limit nonzero).host 0
  retained := NativeBareCorridors.handles out eta positive limit nonzero
  data := NativeBarePriceEdges.data out eta positive limit nonzero
  span := NativeBarePriceEdges.span out eta positive limit nonzero
  change := by rw [NativeBareMetrics.rows_eq]; exact NativeBarePriceEdges.change out eta positive limit nonzero
  parent := by rw [NativeBareMetrics.rows_eq]; exact NativeBareAncestry.parent out eta positive limit nonzero

end UndirectedSSSP.NativeBranchCalendarGeometry
