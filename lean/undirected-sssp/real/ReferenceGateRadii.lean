import ReferenceRadialArms
import ReferenceOwnerRadii

/-! Reference owner bottlenecks across arbitrary full reference rows. A
cheap tree step that changes owners crosses an actual corridor cut, whose
two endpoints have affordable retained arms. Uncut steps preserve a high
bottleneck and its owner. -/
noncomputable section
namespace UndirectedSSSP.ReferenceGateRadii
open scoped NNReal
open ReferenceDetours (Host FullId)
open ReferenceCorridors (EdgeId)
open ReferenceOwners (PaidRoute)
open TruncatedPrim (Dart Walk tail head)
open ReferenceOwnerRadii (route_ids route_walk)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
local notation "Result" => ReferencePivots.Result g included

private abbrev red (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (red out)
private abbrev selected (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected
abbrev owner (out : Result) (x : Host out) := ReferenceRadialReplay.owner out x
abbrev radius (out : Result) (x : Host out) := ((ReferenceRadialArms.prices out).get x).radius

theorem recorded (out : Result) (x : Host out) :
    ∃ vs ids,ReferenceCorridors.pivotBits out (owner out x)=true ∧ PaidRoute out (owner out x) x vs ids (radius out x) := by
  obtain ⟨item,r,vs,ids,read,pivot,route,_,_⟩ := ReferenceRadialArms.recorded_arm out x
  have eq := (ReferenceRadialArms.recovery_owner out read).trans
    (ReferenceOwnerRadii.recovered_owner out read pivot (TruncatedPrim.widen (route_ids route) (route_walk route)))
  change owner out x=r at eq
  exact ⟨vs,ids,by rwa [eq],by rwa [eq]⟩

private theorem propagate_uncut (out : Result) {x y : Host out} {cap : ℝ≥0} {ids : List (EdgeId out)}
    (retained : ids⊆ReferenceOwners.uncut out) (afford : ∀ i∈ids,((red out).get i).weight≤cap)
    (walk : Walk (tagged out) ids x y) :
    owner out y=owner out x ∧ radius out y≤max (radius out x) cap := by
  obtain ⟨_,arm,pivot,rx⟩ := recorded out x
  obtain ⟨_,_,_,ry⟩ := recorded out y
  let bank := arm++ids
  have inside : bank⊆ReferenceOwners.uncut out := List.append_subset.mpr ⟨route_ids rx,retained⟩
  have path : Walk (tagged out) bank (owner out x) y :=
    (TruncatedPrim.widen (List.subset_append_left _ _) (route_walk rx)).append
      (TruncatedPrim.widen (List.subset_append_right _ _) walk)
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out y
  have eq := (ReferenceRadialArms.recovery_owner out read).trans
    (ReferenceOwnerRadii.recovered_owner out read pivot (TruncatedPrim.widen inside path))
  change owner out y=owner out x at eq
  refine ⟨eq,ReferenceOwnerRadii.route_minimax out ry inside ?_ (by rwa [eq])⟩
  intro i mem
  rcases List.mem_append.mp mem with a | b
  · exact (ReferenceRadialArms.route_edges_paid out rx a).trans (le_max_left _ _)
  · exact (afford i b).trans (le_max_right _ _)

private theorem cut_prices (out : Result) {cut} (emitted : cut∈ReferenceCorridors.compile out) :
    radius out (tail (tagged out) cut.edge)≤ReferenceCorridors.price out cut.edge ∧
      radius out (head (tagged out) cut.edge)≤ReferenceCorridors.price out cut.edge := by
  obtain ⟨p,q,left,right⟩ := ReferenceOwnerCoverage.cut_retained_walks out emitted
  have paid {a b : Host out} (pivot : ReferenceCorridors.pivotBits out a=true)
      (path : Walk (tagged out) (ReferenceOwnerCoverage.belowCut out cut) a b) :
      radius out b≤ReferenceCorridors.price out cut.edge := by
    have subset : ReferenceOwnerCoverage.belowCut out cut⊆ReferenceOwners.uncut out :=
      fun _ h => (List.mem_filter.mp h).1
    obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete out b
    obtain ⟨_,_,_,route⟩ := recorded out b
    have eq := (ReferenceRadialArms.recovery_owner out read).trans
      (ReferenceOwnerRadii.recovered_owner out read pivot (TruncatedPrim.widen subset path))
    change owner out b=a at eq
    apply ReferenceOwnerRadii.route_minimax out route subset _ (by rwa [eq])
    exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact ⟨paid p left,paid q right⟩

theorem named (out : Result) {i : EdgeId out} (found : i∈selected out) : i∈out.tree.tree.ids := by
  by_contra absent
  obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (tagged out) (selected out)
    (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h) found
  have span (x : Host out) : Walk (tagged out) out.tree.tree.ids out.tree.tree.root x :=
    ReferenceOwnerCoverage.named_span out.tree.valid (out.tree.allSites ▸ Finset.mem_univ x)
  exact part.separates (part.constant (ReferenceOwnerRadii.named_in_selected out.tree.valid) absent
    ((ReferenceOwnerRadii.reversed (span _)).append (span _)))

def tag (out : Result) (cap : ℝ≥0) (x : Host out) : Option (Host out × ℝ≥0) :=
  if radius out x≤cap then none else some (owner out x,radius out x)

private theorem uncut_tag (out : Result) {x y : Host out} {cap : ℝ≥0} {ids : List (EdgeId out)}
    (retained : ids⊆ReferenceOwners.uncut out) (afford : ∀ i∈ids,((red out).get i).weight≤cap)
    (path : Walk (tagged out) ids x y) : tag out cap x=tag out cap y := by
  have ⟨eq,f⟩ := propagate_uncut out retained afford path
  have b := (propagate_uncut out retained afford (ReferenceOwnerRadii.reversed path)).2
  by_cases cheap : radius out x≤cap
  · have cheapY : radius out y≤cap := f.trans (max_le cheap le_rfl)
    simp [tag,cheap,cheapY]
  · have high : cap<radius out x := lt_of_not_ge cheap
    have costly : ¬ radius out y≤cap := fun z => cheap (b.trans (max_le z le_rfl))
    have tie : radius out x=radius out y := le_antisymm (by simpa [max_eq_left (le_of_not_ge costly)] using b)
      (by simpa [max_eq_left high.le] using f)
    simp only [tag,ite_eq_right costly,tie,eq]

theorem tree_step (out : Result) {x y : Host out} {cap : ℝ≥0} {d : Dart (HostReferencePairs.representatives out.reference.edges).length}
    (found : d.1∈selected out) (pays : ((red out).get d.1).weight≤cap)
    (fromX : tail (tagged out) d=x) (toY : head (tagged out) d=y) : tag out cap x=tag out cap y := by
  subst x y
  by_cases blocked : d.1∈ReferenceOwners.cutIds out
  · obtain ⟨c,emitted,key⟩ := List.mem_map.mp blocked
    have bounds := cut_prices out emitted
    have bound : ReferenceCorridors.price out c.edge≤cap := by
      change ((red out).get c.edge.1).weight≤cap
      rwa [key]
    have a := bounds.1.trans bound
    have b := bounds.2.trans bound
    cases l : c.edge.2 <;> cases r : d.2 <;>
      simp [tail,head,l,key] at a b <;> simp [tag,tail,head,r,a,b]
  · have mem := (ReferenceOwners.uncut_iff out d.1).mpr ⟨named out found,blocked⟩
    apply uncut_tag out (ids:=[d.1]) (fun j hj => List.mem_singleton.mp hj ▸ mem)
      (fun j h => List.mem_singleton.mp h ▸ pays)
    exact .cons ⟨d,List.mem_singleton_self _,rfl,rfl⟩ (.nil _)

theorem full (out : Result) (i : FullId out) {cap : ℝ≥0} (cheap : (out.reference.edges.get i).weight≤cap) :
    tag out cap (out.reference.edges.get i).left = tag out cap (out.reference.edges.get i).right := by
  have path := ReferenceMarkedForest.full_reference_bottleneck out.reference.edges out.first out.connected i
  have go {x y : Host out} (p : MSTCutReplacement.Reach (tagged out)
      ((selected out).toFinset.filter (fun j => ((red out).get j).weight≤(out.reference.edges.get i).weight)) x y) :
      tag out cap x=tag out cap y := by
    induction p with
    | nil => rfl
    | cons a _ ih =>
      obtain ⟨d,member,x,y⟩ := a
      obtain ⟨kept,small⟩ := Finset.mem_filter.mp member
      exact (tree_step out (List.mem_toFinset.mp kept) (small.trans cheap) x y).trans ih
  exact go path

theorem changed {out : Result} {x y : Host out} {cap : ℝ≥0}
    (same : tag out cap x=tag out cap y)
    (diff : owner out x≠owner out y ∨ radius out x≠radius out y) :
    radius out x≤cap ∧ radius out y≤cap := by
  by_cases a : radius out x≤cap <;> by_cases b : radius out y≤cap
  · exact ⟨a,b⟩
  · simp [tag,a,b] at same
  · simp [tag,a,b] at same
  · simp only [tag,ite_eq_right a,ite_eq_right b,Option.some.injEq,Prod.mk.injEq] at same
    exact False.elim (diff.elim (fun e => e same.1) (fun e => e same.2))

end UndirectedSSSP.ReferenceGateRadii
