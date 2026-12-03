import PermanentBands
import TrimmedMetric

/-! A permanent forest defines every band's contraction throughout the
support sequence. The actual metric partitions are built on the clipped
and renumbered subgraph of that contraction. -/
namespace UndirectedSSSP.SparseBands
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk Incident)
open Bottleneck (Path)
open ThresholdComponents (strictEdge)
variable {n m : Nat}

noncomputable abbrev qmap (es : Edges n m) (tau : ℝ≥0) :=
  PhysicalSpanner.group es (PermanentBands.handles es).toFinset tau

theorem arc_iff (es : Edges n m) (core : Finset (Fin m)) (tau : ℝ≥0) (x y : Fin n) :
    ThresholdComponents.arc (PhysicalSpanner.shortPairs es core tau) x y ↔
      strictEdge (PhysicalSpanner.mask es core) tau x y := by
  have one (a b : Fin n) : (a,b)∈PhysicalSpanner.shortPairs es core tau ↔
      ∃ i∈core, (es.get i).left=a ∧ (es.get i).right=b ∧ (es.get i).weight<tau := by
    constructor
    · intro h
      obtain ⟨i,mem,ends⟩ := List.mem_map.mp h
      obtain ⟨keep,short⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
      obtain ⟨l,r⟩ := Prod.mk.inj ends
      exact ⟨i,keep,l,r,short⟩
    · rintro ⟨i,hi,l,r,w⟩
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨FiniteMetric.member_range _,decide_eq_true ⟨hi,w⟩⟩,Prod.ext l r⟩
  constructor
  · rintro (lt | gt)
    · obtain ⟨i,k,l,r,w⟩ := (one _ _).mp lt
      exact ⟨i,_,⟨_,if_pos k,rfl,.inl ⟨l,r⟩⟩,w⟩
    · obtain ⟨i,k,l,r,w⟩ := (one _ _).mp gt
      exact ⟨i,_,⟨_,if_pos k,rfl,.inr ⟨l,r⟩⟩,w⟩
  · rintro ⟨i,w,⟨e,found,pr,ends⟩,short⟩
    by_cases h : i∈core
    · have eq : es.get i=e := by simpa [PhysicalSpanner.mask,h] using found
      subst e
      rcases ends with ⟨l,r⟩ | ⟨l,r⟩
      · exact .inl ((one _ _).mpr ⟨i,h,l,r,pr ▸ short⟩)
      · exact .inr ((one _ _).mpr ⟨i,h,l,r,pr ▸ short⟩)
    · simp [PhysicalSpanner.mask,h] at found

theorem fibers (es : Edges n m) (tau : ℝ≥0) (x y : Fin n) :
    qmap es tau x=qmap es tau y ↔ Path (strictEdge (PhysicalSpanner.mask es (PermanentBands.handles es).toFinset) tau) x y := by
  rw [qmap,PhysicalSpanner.group,ThresholdComponents.components_iff]
  exact ⟨Path.mono (fun h => (arc_iff ..).mp h),Path.mono (fun h => (arc_iff ..).mpr h)⟩

theorem small_identified (es : Edges n m) {tau : ℝ≥0} {e : Fin m} (short : (es.get e).weight<tau) :
    qmap es tau (es.get e).left=qmap es tau (es.get e).right :=
  (fibers ..).mpr ((PermanentBands.tree_edge es e).mono (fun ⟨i,w,h,l⟩ => ⟨i,w,h,l.trans_lt short⟩))

theorem lifted_kernel (es : Edges n m) (ids : List (Fin m)) (inc : (PermanentBands.handles es).toFinset⊆ids.toFinset)
    (tau : ℝ≥0) {x y} (same : qmap es tau x=qmap es tau y) :
    Path (BandContraction.small (OriginalSSSP.Graph (SupportNames.pack es ids)) (qmap es tau) tau) x y := by
  apply ((fibers es tau x y).mp same).mono
  rintro a b ⟨i,w,edge,small⟩
  have r := (SupportNames.packed_edges es ids a b w).mpr ⟨i,PhysicalSpanner.kept es inc edge⟩
  obtain ⟨j,p⟩ := r
  have fiber : qmap es tau a=qmap es tau b := (fibers ..).mpr (.cons ⟨i,w,edge,small⟩ (.nil _))
  exact ⟨fiber,j,w,p,small.le⟩

theorem restore_strict (es : Edges n m) (ids : List (Fin m)) {tau a : ℝ≥0} (scale : tau<a) {s v : Fin n} {w : ℝ≥0}
    (p : OriginalWalk (ZeroContraction.projected (qmap es tau) (OriginalSSSP.Graph (SupportNames.pack es ids)))
      (qmap es tau s) v w) (low : w<a) : ∀ t, qmap es tau t=v → Path (strictEdge (OriginalSSSP.Graph es) a) s t := by
  have raw {k : Finset (Fin m)} {i x y w} (h : Incident (PhysicalSpanner.mask es k) i x w y) :
      Incident (OriginalSSSP.Graph es) i x w y := by
    obtain ⟨e,found,price,ends⟩ := h
    by_cases keep : i∈k
    · exact ⟨e,by simpa [PhysicalSpanner.mask,keep] using found,price,ends⟩
    · simp [PhysicalSpanner.mask,keep] at found
  have fiber {x y} (same : qmap es tau x=qmap es tau y) : Path (strictEdge (OriginalSSSP.Graph es) a) x y :=
    ((fibers es tau x y).mp same).mono (fun ⟨j,v,h,cut⟩ => ⟨j,v,raw h,cut.trans scale⟩)
  induction p with
  | nil => exact fun _ same => fiber same.symm
  | @snoc u v d b i _ edge _ ih =>
    intro t eq
    obtain ⟨x,y,hx,hy,orig⟩ := ZeroContraction.lift_edge _ _ edge
    obtain ⟨j,h⟩ := (SupportNames.packed_edges es ids x y b).mp ⟨i,orig⟩
    have earlier : d<a := (le_add_of_nonneg_right zero_le).trans_lt low
    have price : b<a := (le_add_of_nonneg_left zero_le).trans_lt low
    exact (ih earlier x hx).append (.cons ⟨j,b,raw h,price⟩ (fiber (hy.trans eq.symm)))

noncomputable def quotient (es : Edges n m) (ids : List (Fin m)) (tau : ℝ≥0) :=
  ThresholdComponents.quotient (SupportNames.pack es ids) (qmap es tau)

theorem distances (es : Edges n m) (ids : List (Fin m)) (inc : (PermanentBands.handles es).toFinset⊆ids.toFinset)
    {B : SupportNames.Band} {top : Nat} {i : Fin m}
    (g : SupportNames.Geometry es (PermanentBands.handles es).toFinset B top i) :
    let r := es.get i
    let q := qmap es B.threshold
    let shrunk := quotient es ids B.threshold
    ∃ c d, OriginalSSSP.labels shrunk (q r.left) (q r.right)=some c ∧
      OriginalSSSP.labels (SupportNames.pack es ids) r.left r.right=some d ∧
      B.bottom≤c ∧ c≤d ∧ d≤c+B.bottom ∧ c≤BandOracle.step B.bottom top := by
  let E := SupportNames.pack es ids
  let q := qmap es B.threshold
  let r := es.get i
  let shrunk := quotient es ids B.threshold
  have upper : Path (strictEdge (OriginalSSSP.Graph E) B.upper) r.left r.right := by
    apply g.upperPath.mono
    rintro x y ⟨j,w,h,cheap⟩
    obtain ⟨k,ed⟩ := (SupportNames.packed_edges es ids x y w).mpr ⟨j,PhysicalSpanner.kept es inc h⟩
    exact ⟨k,w,ed,cheap⟩
  obtain ⟨z,path,low⟩ := BandOracle.cheap_path E B.upper upper
  have down := ZeroContraction.project_walk q path
  rw [←ThresholdComponents.project_eq] at down
  obtain ⟨c,found,lowc⟩ := OriginalSSSP.reachable_label down
  obtain ⟨d,lab,_⟩ := OriginalSSSP.reachable_label path
  have solution := OriginalSSSP.valid shrunk (q r.left)
  change OriginalOutput.Valid (OriginalSSSP.Graph (ThresholdComponents.quotient E q)) _ _ at solution
  rw [ThresholdComponents.project_eq] at solution
  obtain ⟨cost,lift,penalty⟩ := BandContraction.lifted_optimum (g := OriginalSSSP.Graph E) (q := q)
    (fun x y e => lifted_kernel es ids inc B.threshold e) r.left r.right _ solution found
  have proj := ZeroContraction.project_walk q (OriginalSSSP.exact_label lab).1
  rw [←ThresholdComponents.project_eq] at proj
  refine ⟨c,d,found,lab,?_,(OriginalSSSP.exact_label found).2 _ proj,?_,lowc.trans (low.trans g.covered)⟩
  · by_contra! lt
    have route := (OriginalSSSP.exact_label found).1
    rw [ThresholdComponents.project_eq] at route
    exact g.lower (restore_strict es ids g.small route lt r.right rfl)
  · exact ((OriginalSSSP.exact_label lab).2 _ lift).trans (penalty.trans (by simpa using add_le_add_left g.mass c))

theorem sparse_query (es : Edges n m) (ids : List (Fin m)) (inc : (PermanentBands.handles es).toFinset⊆ids.toFinset)
    {B : SupportNames.Band} {top : Nat} {i : Fin m}
    (g : SupportNames.Geometry es (PermanentBands.handles es).toFinset B top i) :
    let q := qmap es B.threshold
    let graph := TrimmedMetric.trimmed (quotient es ids B.threshold) (BandOracle.step B.bottom top)
    ∃ d, OriginalSSSP.labels (SupportNames.pack es ids) (es.get i).left (es.get i).right=some d ∧
      ∃ (hs : q (es.get i).left∈TrimmedMetric.sites graph) (ht : q (es.get i).right∈TrimmedMetric.sites graph),
      let packed := TrimmedMetric.compress graph
      let z := BandOracle.estimate packed B.bottom top (TrimmedMetric.number graph _ hs) (TrimmedMetric.number graph _ ht)
      d≤z ∧ z≤4*(BandOracle.factor packed top:ℝ≥0)*d := by
  obtain ⟨c,d,fc,fd,lo,contract,lift,cap⟩ := distances es ids inc g
  exact ⟨d,fd,TrimmedMetric.small_query _ _ _ top _ _ fc cap g.positive lo contract lift cap⟩

end UndirectedSSSP.SparseBands
