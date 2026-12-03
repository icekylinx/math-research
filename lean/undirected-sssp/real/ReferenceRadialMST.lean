import ReferenceRadialAuxiliary

/-! Numerical minimax replacement in the actual pivot-identified radial
auxiliary. A removed corridor edge is replaced by its two retained
bounded rays after identifying the pivots. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialMST

open scoped NNReal
open OriginalOutput (Incident)
open ReferenceDetours (Host FullId)
open TruncatedPrim (Graph Walk Dart tail head)
open MSTTreeBuilder (Named Good)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)
private abbrev selected (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected

private theorem tree_kept {n m : Nat} {W : Type*} {g : Graph n m W} {selected : List (Fin m)} {t : Named n m}
    (good : Good g selected t) : t.ids⊆selected := by
  induction good with
  | vertex => simp [Named.ids]
  | join _ _ d kept _ _ _ il ir =>
    intro i held
    rcases List.mem_cons.mp held with rfl | later
    · exact kept
    · rcases List.mem_append.mp later with left | right
      · exact il left
      · exact ir right

private theorem tree_reaches {n m : Nat} {W : Type*} {g : Graph n m W} {selected : List (Fin m)} {t : Named n m}
    (good : Good g selected t) {x : Fin n} (site : x∈t.sites) :
    Walk g t.ids t.root x := by
  induction good with
  | vertex v =>
    have eq : x=v := Finset.mem_singleton.mp site
    subst x
    exact .nil _
  | @join l r gl gr d kept source target separate il ir =>
    rcases Finset.mem_union.mp site with left | right
    · exact TruncatedPrim.widen (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) (il left)
    · have join : Walk g (Named.join l d r).ids l.root r.root :=
        .cons ⟨d,List.mem_cons_self,source,target⟩ (.nil _)
      exact join.append (TruncatedPrim.widen (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) (ir right))

private theorem tree_reverse {n m : Nat} {W : Type*} {g : Graph n m W} {ids : List (Fin m)}
    {x y : Fin n} (p : Walk g ids x y) : Walk g ids y x := by
  apply Kruskal.reverse_path (r := TruncatedPrim.arc g ids) ?_ p
  rintro a b ⟨⟨i,face⟩,kept,rfl,rfl⟩
  exact ⟨(i,!face),kept,by cases face <;> rfl,by cases face <;> rfl⟩

/-- Every selected original reference edge survives conversion to the
named rooted tree. This concerns the actual IDs, including tied prices. -/
theorem rooted_ids (out : Result) (i : ReferenceCorridors.EdgeId out) :
    i∈out.tree.tree.ids ↔ i∈selected out := by
  let graph := tagged out
  have retains (j : ReferenceCorridors.EdgeId out) (kept : j∈out.tree.tree.ids) :
      graph.edge j∈Kruskal.forest (TruncatedPrim.input graph) :=
    (ReferenceMarkedForest.union_fixed out.first out.connected j).mp (tree_kept out.tree.valid kept)
  have spans (j : ReferenceCorridors.EdgeId out) :
      Walk graph out.tree.tree.ids (graph.edge j).x (graph.edge j).y := by
    have every (v : Host out) : v∈out.tree.tree.sites := out.tree.allSites ▸ Finset.mem_univ v
    exact (tree_reverse (tree_reaches out.tree.valid (every (graph.edge j).x))).append
      (tree_reaches out.tree.valid (every (graph.edge j).y))
  exact (ForestCuts.fixed graph _ retains spans i).trans (ReferenceMarkedForest.union_fixed out.first out.connected i).symm

abbrev AuxiliarySite (out : Result) := Fin (out.reference.index.size+1)
open ReferenceRadialAuxiliary (project)

/-- Actual preserved owner-arm darts below the indicated numerical price.
Endpoints are read after identifying all actual pivots into vertex zero. -/
def ArmArc (out : Result) (cap : ℝ≥0) (x y : AuxiliarySite out) : Prop :=
  ∃ d : Dart (HostReferencePairs.representatives out.reference.edges).length,
    d.1∈ReferenceOwners.uncut out ∧ ReferenceCorridors.price out d≤cap ∧
    project out (tail (tagged out) d)=x ∧ project out (head (tagged out) d)=y

private theorem arm_symmetric (out : Result) (cap : ℝ≥0) {x y : AuxiliarySite out}
    (edge : ArmArc out cap x y) : ArmArc out cap y x := by
  obtain ⟨⟨i,face⟩,kept,cheap,rfl,rfl⟩ := edge
  exact ⟨(i,!face),kept,cheap,by cases face <;> rfl,by cases face <;> rfl⟩

private theorem projected_arms (out : Result) (cap : ℝ≥0)
    {ids : List (ReferenceCorridors.EdgeId out)} {x y : Host out}
    (retained : ids⊆ReferenceOwners.uncut out)
    (paid : ∀ i∈ids,((reduced out).get i).weight≤cap)
    (path : Walk (tagged out) ids x y) :
    Bottleneck.Path (ArmArc out cap) (project out x) (project out y) :=
  by
    induction path with
    | nil => exact .nil _
    | cons edge rest ih =>
      obtain ⟨d,kept,src,dst⟩ := edge
      exact .cons ⟨d,retained kept,paid _ kept,congrArg (project out) src,congrArg (project out) dst⟩ ih

private theorem cut_substitution (out : Result) (cap : ℝ≥0) {cut}
    (emitted : cut∈ReferenceCorridors.compile out) (cheap : ReferenceCorridors.price out cut.edge≤cap) :
    Bottleneck.Path (ArmArc out cap) (project out (tail (tagged out) cut.edge))
      (project out (head (tagged out) cut.edge)) := by
  obtain ⟨lo,hi,left,right⟩ := ReferenceOwnerCoverage.cut_retained_walks out emitted
  have leaves : ReferenceOwnerCoverage.belowCut out cut⊆ReferenceOwners.uncut out :=
    fun _ kept => (List.mem_filter.mp kept).1
  have price : ∀ i∈ReferenceOwnerCoverage.belowCut out cut,((reduced out).get i).weight≤cap := by
    intro i kept
    exact (decide_eq_true_eq.mp (List.mem_filter.mp kept).2).trans cheap
  have leftArm := projected_arms out cap leaves price left
  have rightArm := projected_arms out cap leaves price right
  rw [show project out cut.upper=0 from ite_eq_left lo] at leftArm
  rw [show project out cut.lower=0 from ite_eq_left hi] at rightArm
  exact (Kruskal.reverse_path (fun h => arm_symmetric out cap h) leftArm).append rightArm

private theorem same_physical (out : Result) (cap : ℝ≥0)
    {a b : Dart (HostReferencePairs.representatives out.reference.edges).length}
    (same : a.1=b.1)
    (path : Bottleneck.Path (ArmArc out cap) (project out (tail (tagged out) a)) (project out (head (tagged out) a))) :
    Bottleneck.Path (ArmArc out cap) (project out (tail (tagged out) b)) (project out (head (tagged out) b)) := by
  rcases a with ⟨i,first⟩
  rcases b with ⟨j,second⟩
  change i=j at same
  subst j
  have back := Kruskal.reverse_path (fun h => arm_symmetric out cap h) path
  cases first <;> cases second <;> assumption

private theorem selected_substitution (out : Result) (cap : ℝ≥0)
    (d : Dart (HostReferencePairs.representatives out.reference.edges).length)
    (chosen : d.1∈selected out) (cheap : ReferenceCorridors.price out d≤cap) :
    Bottleneck.Path (ArmArc out cap) (project out (tail (tagged out) d)) (project out (head (tagged out) d)) := by
  by_cases cut : d.1∈ReferenceOwners.cutIds out
  · obtain ⟨row,emitted,same⟩ := List.mem_map.mp cut
    have below : ReferenceCorridors.price out row.edge≤cap := by
      change ((reduced out).get row.edge.1).weight≤cap
      rw [same]
      exact cheap
    exact same_physical out cap same (cut_substitution out cap emitted below)
  · have held := (ReferenceOwners.uncut_iff out d.1).mpr ⟨(rooted_ids out _).mpr chosen,cut⟩
    exact .cons ⟨d,held,cheap,rfl,rfl⟩ (.nil _)

/-- Every full reference row has an equal-or-cheaper bottleneck replacement
through only actual retained arm darts in the pivot-identified graph. -/
theorem full_replacement (out : Result) (i : FullId out) :
    let e := out.reference.edges.get i
    Bottleneck.Path (ArmArc out e.weight) (project out e.left) (project out e.right) := by
  let row := out.reference.edges.get i
  have projected {x y : Host out}
      (route : MSTCutReplacement.Reach (tagged out)
        ((selected out).toFinset.filter (fun j => ((reduced out).get j).weight≤row.weight)) x y) :
      Bottleneck.Path (ArmArc out row.weight) (project out x) (project out y) := by
    induction route with
    | nil => exact .nil _
    | cons edge rest ih =>
      obtain ⟨d,admitted,src,dst⟩ := edge
      obtain ⟨kept,cheap⟩ := Finset.mem_filter.mp admitted
      have replacement := selected_substitution out row.weight d (List.mem_toFinset.mp kept) cheap
      exact (src ▸ dst ▸ replacement).append ih
  exact projected (ReferenceMarkedForest.full_reference_bottleneck out.reference.edges out.first out.connected i)

/-- The tested radial representatives retain the same replacement property,
with their actual auxiliary price, including their own detour. -/
theorem radial_replacement (out : Result) (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out)
    (i : Fin (ReferenceRadialAuxiliary.select out eta d).count) :
    let e := ((ReferenceRadialAuxiliary.select out eta d).rows.get i)
    Bottleneck.Path (ArmArc out e.weight) (project out e.left) (project out e.right) := by
  rw [ReferenceRadialAuxiliary.selected_read]
  let id := (ReferenceRadialAuxiliary.select out eta d).ids.get i
  have lower := full_replacement out id
  apply lower.mono
  rintro x y ⟨dart,kept,small,src,dst⟩
  exact ⟨dart,kept,small.trans (le_add_right le_rfl),src,dst⟩

/-- An edge of a replacement path is a real preserved arm incidence in
the literal compiled auxiliary, not just an abstract relation. -/
theorem arc_incident (out : Result) (eta : ℝ≥0) (d : ReferenceRadialAuxiliary.Detours out)
    {cap : ℝ≥0} {x y : AuxiliarySite out} (edge : ArmArc out cap x y) :
    ∃ j w, Incident (OriginalSSSP.Graph (ReferenceRadialAuxiliary.auxiliary out eta d)) j x w y ∧ w≤cap := by
  obtain ⟨dart,retained,paid,src,dst⟩ := edge
  obtain ⟨i,inc⟩ := ReferenceRadialAuxiliary.arm_support out eta d dart retained
  exact ⟨i,ReferenceCorridors.price out dart,src ▸ dst ▸ inc,paid⟩

end UndirectedSSSP.ReferenceRadialMST
