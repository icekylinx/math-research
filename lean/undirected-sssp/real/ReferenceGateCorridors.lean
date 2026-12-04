import ReferenceGateRadii

/-! Price-respecting paths in the literal coarse corridor graph. The
projection drops uncut tree edges and keeps each crossing's actual cut ID. -/
noncomputable section
namespace UndirectedSSSP.ReferenceGateCorridors
open scoped NNReal
open ReferenceDetours (Host FullId)
open TruncatedPrim (Dart Walk tail head)
open OriginalOutput (OriginalWalk)
open Bottleneck (Path)
open ReferenceGateRadii (owner)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
local notation "Result" => ReferencePivots.Result g included
private abbrev red (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (red out)
private abbrev ids (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected

def Arc (out : Result) (limit : ℝ≥0) (x y : Host out) : Prop :=
  ∃ c∈ReferenceCorridors.compile out,ReferenceCorridors.price out c.edge≤limit ∧
    ((c.upper=x ∧ c.lower=y) ∨ (c.lower=x ∧ c.upper=y))

theorem Arc.reverse {out : Result} {limit x y} (h : Arc out limit x y) : Arc out limit y x := by
  obtain ⟨c,mem,bound,ends⟩ := h
  exact ⟨c,mem,bound,ends.elim (fun e => .inr e.symm) (fun e => .inl e.symm)⟩

private theorem uncut_owner (out : Result) {x y : Host out}
    (walk : Walk (tagged out) (ReferenceOwners.uncut out) x y) : owner out x=owner out y := by
  obtain ⟨_,ds,pivot,route⟩ := ReferenceGateRadii.recorded out x
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out y
  exact ((ReferenceRadialArms.recovery_owner out read).trans
    (ReferenceOwnerRadii.recovered_owner out read pivot
      ((TruncatedPrim.widen (ReferenceOwnerRadii.route_ids route) (ReferenceOwnerRadii.route_walk route)).append walk))).symm

private theorem cut_owner (out : Result) {cut} (emitted : cut∈ReferenceCorridors.compile out) :
    owner out (tail (tagged out) cut.edge)=cut.upper ∧ owner out (head (tagged out) cut.edge)=cut.lower := by
  obtain ⟨a,b,readA,readB,ownerA,ownerB,_,_⟩ := ReferenceOwnerRadii.cut_radii out emitted
  exact ⟨(ReferenceRadialArms.recovery_owner out readA).trans ownerA,
    (ReferenceRadialArms.recovery_owner out readB).trans ownerB⟩

private theorem named (out : Result) {i : ReferenceCorridors.EdgeId out} (found : i∈ids out) : i∈out.tree.tree.ids := by
  by_contra absent
  obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (tagged out) (ids out)
    (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h) found
  have span (x : Host out) : Walk (tagged out) out.tree.tree.ids out.tree.tree.root x :=
    ReferenceOwnerCoverage.named_span out.tree.valid (out.tree.allSites ▸ Finset.mem_univ x)
  exact part.separates (part.constant (ReferenceOwnerRadii.named_in_selected out.tree.valid) absent
    ((ReferenceOwnerRadii.reversed (span _)).append (span _)))

private theorem tree_step (out : Result) {d : Dart (HostReferencePairs.representatives out.reference.edges).length} {limit : ℝ≥0}
    (kept : d.1∈ids out) (price : ((red out).get d.1).weight≤limit) :
    Path (Arc out limit) (owner out (tail (tagged out) d)) (owner out (head (tagged out) d)) := by
  by_cases cut : d.1∈ReferenceOwners.cutIds out
  · obtain ⟨c,mem,key⟩ := List.mem_map.mp cut
    have bounds := cut_owner out mem
    have fee : ReferenceCorridors.price out c.edge≤limit := by
      change ((red out).get c.edge.1).weight≤limit
      rwa [key]
    apply Path.cons (b:=owner out (head (tagged out) d)) _ (.nil _)
    refine ⟨c,mem,fee,?_⟩
    cases l : c.edge.2 <;> cases r : d.2 <;>
      simp only [tail,head,l,key,Bool.false_eq_true,ite_false,ite_true] at bounds <;>
      simp only [tail,head,r,Bool.false_eq_true,ite_false,ite_true,bounds]
      <;> simp
  · have available := (ReferenceOwners.uncut_iff out d.1).mpr ⟨named out kept,cut⟩
    rw [uncut_owner out (.cons ⟨d,available,rfl,rfl⟩ (.nil _))]
    exact .nil _

theorem full_row (out : Result) (i : FullId out) :
    Path (Arc out (out.reference.edges.get i).weight) (owner out (out.reference.edges.get i).left)
      (owner out (out.reference.edges.get i).right) := by
  have route := ReferenceMarkedForest.full_reference_bottleneck out.reference.edges out.first out.connected i
  have convert {x y} (path : MSTCutReplacement.Reach (tagged out)
      ((ids out).toFinset.filter (fun j => ((red out).get j).weight≤(out.reference.edges.get i).weight)) x y) :
      Path (Arc out (out.reference.edges.get i).weight) (owner out x) (owner out y) := by
    induction path with
    | nil => exact .nil _
    | cons edge _ ih =>
      obtain ⟨d,mem,src,dst⟩ := edge
      obtain ⟨kept,price⟩ := Finset.mem_filter.mp mem
      exact (src ▸ dst ▸ tree_step out (List.mem_toFinset.mp kept) price).append ih
  exact convert route

theorem mono {out : Result} {a b : ℝ≥0} (le : a≤b) {x y : Host out} (p : Path (Arc out a) x y) : Path (Arc out b) x y :=
  p.mono (fun ⟨c,kept,small,ends⟩ => ⟨c,kept,small.trans le,ends⟩)

theorem full_walk (out : Result) {x y : Host out} {w : ℝ≥0}
    (walk : OriginalWalk out.reference.graph x y w) :
    Path (Arc out w) (owner out x) (owner out y) := by
  induction walk with
  | nil => exact .nil _
  | @snoc x y a b id prior row _ ih =>
    obtain ⟨r,look,eq,ends⟩ := row
    have actual : out.reference.edges.get id=r := Option.some.inj look
    subst r
    have edge := full_row out id
    rw [eq] at edge
    have joined : Path (Arc out b) (owner out x) (owner out y) := by
      rcases ends with ⟨l,r⟩ | ⟨r,l⟩
      · simpa [l,r] using edge
      · simpa [l,r] using Kruskal.reverse_path (fun h => h.reverse) edge
    exact (mono (le_add_right le_rfl) ih).append (mono (le_add_left le_rfl) joined)

theorem pivot_fixed (out : Result) (x : Host out) (mark : ReferenceCorridors.pivotBits out x=true) : owner out x=x := by
  obtain ⟨r,read⟩ := ReferenceOwnerCoverage.complete out x
  exact (ReferenceRadialArms.recovery_owner out read).trans (ReferenceOwnerRadii.recovered_owner out read mark (.nil _))

theorem owner_fixed (out : Result) (x : Host out) : owner out (owner out x)=owner out x := by
  obtain ⟨_,_,mark,_⟩ := ReferenceGateRadii.recorded out x
  exact pivot_fixed out _ mark

end UndirectedSSSP.ReferenceGateCorridors
