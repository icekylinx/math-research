import NativeGraftNormalizedSource
import NativePreplacementClocks
import NativeMountedExteriorBudget

/-! Tag the positive exterior joins of the retained physical certificate
with their original integer gate. Zero tags carry every physical atom
edge and its full price. Erasing the tags recovers the same tree. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedPaintedGates
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeRecordLegs (Outer)
open NativeGraftInnerSources (Shape)
open NativeGraftSourceMap (map edge)
variable {N : Nat}
abbrev Tagged (N : Nat) := Tree N (ℝ≥0×ℝ) Nat
abbrev Gate (N : Nat) := Link N (ℝ≥0×ℝ) Nat
abbrev RealTree (N : Nat) := Tree N ℝ≥0 ℝ

def blank (t : RealTree N) : Tagged N := map id (fun e=>(e.id,e.height)) (fun _=>0) t
def physical (t : Tagged N) : RealTree N := map id (fun e=>e.id.1) (fun e=>e.id.2) t
def fee (e : Gate N) : ℝ := e.id.1

theorem erase_blank (t : RealTree N) : physical (blank t)=t := by
  induction t with
  | leaf => rfl
  | join l e r il ir => change Tree.join (physical (blank l)) e (physical (blank r))=_
                        rw [il,ir]

theorem zero (t : RealTree N) (a : Gate N) (atA : a∈(blank t).links) : a.height=0 := by
  rw [blank,NativeGraftSourceMap.links] at atA
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp atA
  rfl

theorem blank_ordered (t : RealTree N) : (blank t).Ordered := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    refine ⟨il,ir,?_⟩
    intro a held
    rcases List.mem_append.mp held with left|right
    · exact (zero l a left).le
    · exact (zero r a right).le

theorem mass (t : Tagged N) :
    NativeExteriorMassRatios.mass fee t=NativePreplacementClocks.weight (physical t) := by
  simp only [NativeExteriorMassRatios.mass,NativePreplacementClocks.weight,physical,
    NativeGraftSourceMap.links,List.map_map,Function.comp_def,edge]
  rfl

theorem size (t : Tagged N) : t.links.length=(physical t).links.length := by
  simp only [physical,NativeGraftSourceMap.links,List.length_map]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit p idx ε)
local notation "K" => NativeGraftCombinedNames.Count q
local notation "O" => NativeGraftCombinedForest.Edge q
local notation "width" => NativeBufferedWidths.width idx ε
local notation "source" => NativeGraftCombinedForest.tree b
local notation "rows" => NativeShadowMerge.records q limit
local notation "roots" => NativeCatalogBoundaries.trees rows
local notation "state" => NativeGraftCombinedRoster.state b

def outer (e : O) : Gate K :=
  let a := NativeGraftCombinedForest.outer (index:=idx) (ε:=ε) e
  ⟨a.tail,a.head,(a.id,a.height),e.height⟩

def paint : Outer q→Tagged K
  | .leaf x => blank (NativeGraftCombinedPockets.build b (.leaf x))
  | .join l e r =>
    if e.height=0 then blank (NativeGraftCombinedPockets.build b (.join l e r))
    else .join (paint l) (outer (idx:=idx) (ε:=ε) e) (paint r)

theorem exact_tree (t : Outer q) : physical (paint b t)=source t := by
  induction t with
  | leaf => exact erase_blank _
  | join l e r il ir =>
    by_cases free : e.height=0
    · simp only [paint,NativeGraftCombinedForest.tree,if_pos free,erase_blank]
    · simp only [paint,NativeGraftCombinedForest.tree,if_neg free]
      change Tree.join (physical (paint b l)) _ (physical (paint b r))=_
      rw [il,ir] <;> rfl

theorem widths (t : Outer q) (a : Gate K) (held : a∈(paint b t).links) :
    a.height=0 ∨ ∃e∈t.links,a.height=e.height ∧ a.id.2=width e.height := by
  induction t with
  | leaf => exact .inl (zero _ _ held)
  | join l e r il ir =>
    by_cases free : e.height=0
    · rw [paint,if_pos free] at held
      exact .inl (zero _ _ held)
    · rw [paint,if_neg free] at held
      rcases List.mem_cons.mp held with rfl|sub
      · exact .inr ⟨e,List.mem_cons_self,rfl,rfl⟩
      · rcases List.mem_append.mp sub with left|right
        · rcases il left with trivial|⟨z,atZ,eq,w⟩
          · exact .inl trivial
          · exact .inr ⟨z,List.mem_cons_of_mem _ (List.mem_append_left _ atZ),eq,w⟩
        · rcases ir right with trivial|⟨z,atZ,eq,w⟩
          · exact .inl trivial
          · exact .inr ⟨z,List.mem_cons_of_mem _ (List.mem_append_right _ atZ),eq,w⟩

theorem ordered (t : Outer q) (law : t.Ordered) : (paint b t).Ordered := by
  induction t with
  | leaf => exact blank_ordered _
  | join l e r il ir =>
    by_cases free : e.height=0
    · rw [paint,if_pos free];exact blank_ordered _
    · rw [paint,if_neg free]
      refine ⟨il law.1,ir law.2.1,?_⟩
      intro a inside
      rcases List.mem_append.mp inside with left|right
      · rcases widths b l a left with z|⟨v,atV,eq,_⟩
        · rw [z];exact Nat.zero_le _
        · rw [eq];exact law.2.2 v (List.mem_append_left _ atV)
      · rcases widths b r a right with z|⟨v,atV,eq,_⟩
        · rw [z];exact Nat.zero_le _
        · rw [eq];exact law.2.2 v (List.mem_append_right _ atV)

private theorem child {t : RealTree N} (u : Node t) (ordered_ : t.Ordered) : u.tree.Ordered := by
  induction u with
  | root => exact ordered_
  | left _ ih => exact ih ordered_.1
  | right _ ih => exact ih ordered_.2.1

def scale (h : Nat) : ℝ := (335/32:ℝ)*(NativeShadowFinish.price q limit h:ℝ)

/-- The upper bound is obtained from the ordered physical subtree and the
actual price of the same physical edge, including an inner atom edge. -/
theorem funded (eps : 0<ε) (t : Outer q) (listed : t∈roots)
    (u : Node (paint b t)) (l r : Tagged K) (g : Gate K) (atU : u.tree=.join l g r) (high : 0<g.height)
    (a : Gate K) (atA : a∈u.tree.links) : fee a≤2*scale (q:=q) (limit:=limit) g.height := by
  have sourceIn : source t∈NativeGraftCombinedRoster.complete (NativeGraftCombinedForest.forest b) :=
    List.mem_append_left _ (List.mem_map_of_mem listed)
  have present := (NativeGraftCombinedRoster.stored b eps _ _).mpr ⟨sourceIn,rfl⟩
  have order := NativeGraftSourceHierarchy.actual b eps present
  rw [←exact_tree b t] at order
  let sourceNode := NativeGraftSourceMap.subtree id (fun e : Gate K=>e.id.1) (fun e=>e.id.2) u
  have atNode : sourceNode.tree=physical u.tree := NativeGraftSourceMap.at_node _ _ _ _
  have localOrder := child sourceNode order
  rw [atNode] at localOrder
  let RealEdge := NativeGraftSourceMap.edge id (fun e : Gate K=>e.id.1) (fun e=>e.id.2)
  have used : RealEdge a∈(physical u.tree).links := by
    rw [physical,NativeGraftSourceMap.links];exact List.mem_map_of_mem atA
  have original : RealEdge a∈(source t).links := by
    rw [←exact_tree b t,physical,NativeGraftSourceMap.links]
    exact List.mem_map_of_mem (NativeLocalShoulders.links u atA)
  have bound := (NativeGraftCombinedMetric.priced b eps present original).2
  have gate : g∈(paint b t).links := NativeLocalShoulders.links u (by rw [atU];exact List.mem_cons_self)
  obtain ⟨e,_,id_,amount⟩ := (widths b t g gate).resolve_left high.ne'
  have unit : g.id.2=width g.height := by simpa only [id_] using amount
  rw [atU] at used localOrder
  have under : a.id.2≤g.id.2 := NativeGraftSourceHierarchy.under localOrder used
  rw [unit,NativeBufferedWidths.width_eq idx ε _ high.ne'] at under
  have small : 0<(ε:ℝ) := by exact_mod_cast eps
  have price := mul_le_mul_of_nonneg_left under (by positivity : 0≤335/(ε:ℝ))
  change fee a≤335/(ε:ℝ)*a.id.2 at bound
  apply (bound.trans price).trans
  unfold scale
  have v : 0≤(NativeShadowFinish.price q limit g.height:ℝ) := NNReal.coe_nonneg _
  field_simp [small.ne'] <;> nlinarith

theorem parity (eps : 0<ε) (t : Outer q) (listed : t∈roots) (k : Nat) :
    NativeExteriorMassRatios.bill fee (scale (q:=q) (limit:=limit)) k (paint b t) none≤4*((source t).links.length:ℝ) := by
  obtain ⟨r,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp listed
  rw [←exact_tree b t,←size]
  apply NativeExteriorMassRatios.bound fee _ (NativeGateIndex.table q limit).values.size _ _ _ (ordered b t (NativeIntegerRouting.ordered rows t listed)) _ _ _ k
  · intro h hp hi
    have val : 0<(NativeShadowFinish.price q limit h:ℝ) := by exact_mod_cast NativeOuterMetric.positive q limit h (Nat.lt_succ_of_le hi) hp
    exact mul_pos (by norm_num) val
  · intro a d hp gap last
    have grow : 2*(NativeShadowFinish.price q limit a:ℝ)≤(NativeShadowFinish.price q limit d:ℝ) := by
      exact_mod_cast NativeGatePlateauMultiplicity.growth q limit a d hp gap last
    simpa only [scale,mul_left_comm] using mul_le_mul_of_nonneg_left grow (by norm_num : 0≤(335/32:ℝ))
  · intro a atA
    rcases widths b t a atA with free|⟨e,atE,same,_⟩
    · rw [free];exact Nat.zero_le _
    · obtain ⟨raw,_,_,height⟩ := NativeOuterMetric.numbered q limit r t stored e atE
      rw [same,height];exact Nat.le_of_lt_succ raw.height.isLt
  · exact funded b eps t listed
  · exact fun a _=>NNReal.coe_nonneg _

end UndirectedSSSP.NativeAssignedPaintedGates
