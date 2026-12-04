import ReferenceOwnerSeparation

/-! Compare the exact recorded owner radius with any other retained arm.
Every edge of the recorded simple path is forced by its fundamental cut.
The retained sides of a corridor therefore pay the recorded endpoint radii. -/

noncomputable section

namespace UndirectedSSSP.ReferenceOwnerRadii

open scoped NNReal
open TruncatedPrim (Graph Dart Walk tail head)
open MSTTreeBuilder (Named Good)
open ReferenceDetours (Host)
open ReferenceCorridors (EdgeId)
open ReferenceOwners (PaidRoute)
open ReferenceOwnerSeparation (Fundamental)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges
private abbrev tagged (out : Result) := ReferenceMarkedForest.graph (reduced out)
private abbrev selected (out : Result) := ReferenceMarkedForest.unionIds out.first out.connected

theorem named_in_selected {n m : Nat} {W : Type*} {g : Graph n m W}
    {full : List (Fin m)} {t : Named n m} (good : Good g full t) : t.ids⊆full := by
  induction good with
  | vertex => simp [Named.ids]
  | @join l r gl gr d keep left right separate il ir =>
    intro i retained
    rcases List.mem_cons.mp retained with rfl | rest
    · exact keep
    · rcases List.mem_append.mp rest with first | last
      · exact il first
      · exact ir last

private theorem uncut_selected (out : Result) : ReferenceOwners.uncut out⊆selected out :=
  fun i h => named_in_selected out.tree.valid ((ReferenceOwners.uncut_iff out i).mp h).1

private theorem adjacent {out : Result} {x y : Host out} {id : EdgeId out}
    (used : (y,id)∈ReferenceOwners.adjacency out x) :
    ((reduced out).get id).left=x ∧ ((reduced out).get id).right=y ∨
      ((reduced out).get id).left=y ∧ ((reduced out).get id).right=x := by
  obtain ⟨actual,_,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp used
  obtain ⟨e,read,weight,ends⟩ := actual
  have same : (reduced out).get id=e := Option.some.inj read
  rwa [same]

private theorem adjacent_kept {out : Result} {x y : Host out} {id : EdgeId out}
    (used : (y,id)∈ReferenceOwners.adjacency out x) :
    id∈ReferenceOwners.uncut out :=
  ((ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp used).2.1

private theorem one_dart (out : Result) {x y : Host out} {id : EdgeId out}
    (used : (y,id)∈ReferenceOwners.adjacency out x) :
    ∃ d : Dart (HostReferencePairs.representatives out.reference.edges).length,
      d.1=id ∧ tail (tagged out) d=x ∧ head (tagged out) d=y := by
  rcases adjacent used with ⟨first,last⟩ | ⟨last,first⟩
  · exact ⟨(id,false),rfl,first,last⟩
  · exact ⟨(id,true),rfl,first,last⟩

private theorem route_site {out : Result} {root end_ vertices ids radius}
    (path : PaidRoute out root end_ vertices ids radius) : end_∈vertices := by
  cases path <;> exact List.mem_cons_self

private theorem route_endpoints {out : Result} {root end_ vertices ids radius}
    (path : PaidRoute out root end_ vertices ids radius) {id : EdgeId out} (found : id∈ids) :
    ((reduced out).get id).left∈vertices ∧ ((reduced out).get id).right∈vertices := by
  induction path with
  | seed => contradiction
  | @step x y vs before r i past edge fresh ih =>
    rcases List.mem_cons.mp found with rfl | previously
    · have left : x∈y::vs := List.mem_cons_of_mem _ (route_site past)
      rcases adjacent edge with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨a.symm ▸ left,b.symm ▸ List.mem_cons_self⟩
      · exact ⟨a.symm ▸ List.mem_cons_self,b.symm ▸ left⟩
    · obtain ⟨left,right⟩ := ih previously
      exact ⟨List.mem_cons_of_mem _ left,List.mem_cons_of_mem _ right⟩

theorem route_ids {out : Result} {root end_ vertices ids radius}
    (path : PaidRoute out root end_ vertices ids radius) : ids⊆ReferenceOwners.uncut out := by
  induction path with
  | seed => exact fun _ h => (List.not_mem_nil h).elim
  | step past edge fresh ih =>
    intro id atId
    rcases List.mem_cons.mp atId with rfl | earlier
    · exact adjacent_kept edge
    · exact ih earlier

theorem route_walk {out : Result} {root end_ vertices ids radius}
    (route : PaidRoute out root end_ vertices ids radius) : Walk (tagged out) ids root end_ := by
  induction route with
  | seed => exact .nil _
  | @step x y vs previous r j past edge fresh ih =>
    obtain ⟨d,key,a,b⟩ := one_dart out edge
    exact (TruncatedPrim.widen (List.subset_cons_self _ _) ih).append
      (.cons ⟨d,key.symm ▸ List.mem_cons_self,a,b⟩ (.nil _))

private theorem chosen_cross (out : Result) {i : EdgeId out}
    (part : Fundamental (tagged out) (selected out) i) {x y : Host out}
    (edge : (y,i)∈ReferenceOwners.adjacency out x) :
    part.side x≠part.side y := by
  rcases adjacent edge with ⟨a,b⟩ | ⟨a,b⟩
  · exact a ▸ b ▸ part.separates
  · exact Ne.symm (a ▸ b ▸ part.separates)

private theorem other_cross (out : Result) {i j : EdgeId out}
    (part : Fundamental (tagged out) (selected out) i) {x y : Host out}
    (edge : (y,j)∈ReferenceOwners.adjacency out x) (different : j≠i) :
    part.side x=part.side y := by
  have same : part.side ((reduced out).get j).left=part.side ((reduced out).get j).right := by
    by_contra differentSide
    exact different (part.only j (uncut_selected out (adjacent_kept edge)) differentSide)
  rcases adjacent edge with ⟨a,b⟩ | ⟨a,b⟩
  · exact a ▸ b ▸ same
  · exact (a ▸ b ▸ same).symm

/-- Every edge on the recorded simple route separates that route's two
endpoints in its fundamental partition. -/
private theorem route_cross {out : Result} {root end_ vertices ids radius}
    (path : PaidRoute out root end_ vertices ids radius) {id : EdgeId out}
    (part : Fundamental (tagged out) (selected out) id) (found : id∈ids) :
    part.side root≠part.side end_ := by
  induction path with
  | seed => contradiction
  | @step x y vs prior r j past edge fresh ih =>
    rcases List.mem_cons.mp found with same | earlier
    · subst id
      have absent : j∉prior := by
        intro before
        obtain ⟨left,right⟩ := route_endpoints past before
        rcases adjacent edge with ⟨a,b⟩ | ⟨a,b⟩
        · exact fresh (b ▸ right)
        · exact fresh (a ▸ left)
      have color := part.constant (fun _ h => uncut_selected out (route_ids past h)) absent (route_walk past)
      exact fun eq => chosen_cross out part edge (color.symm.trans eq)
    · have other : j≠id := by
        intro same
        subst j
        obtain ⟨left,right⟩ := route_endpoints past earlier
        rcases adjacent edge with ⟨a,b⟩ | ⟨a,b⟩
        · exact fresh (b ▸ right)
        · exact fresh (a ▸ left)
      have ends := other_cross out part edge other
      exact fun eq => ih earlier (eq.trans ends.symm)

private theorem radius_bound {out : Result} {root end_ vertices ids radius}
    (path : PaidRoute out root end_ vertices ids radius) {high : ℝ≥0}
    (paid : ∀ i∈ids,((reduced out).get i).weight≤high) : radius≤high := by
  induction path with
  | seed => exact zero_le
  | step past edge fresh ih =>
    exact max_le (ih (fun j h => paid j (List.mem_cons_of_mem _ h))) (paid _ List.mem_cons_self)

/-- The simple recorded arm minimizes the bottleneck among all retained
walks between these endpoints. -/
theorem route_minimax (out : Result) {root x vs ids radius} (route : PaidRoute out root x vs ids radius)
    {cap : ℝ≥0} {keep : List (EdgeId out)} (subset : keep⊆ReferenceOwners.uncut out)
    (paid : ∀ i∈keep,((reduced out).get i).weight≤cap) (walk : Walk (tagged out) keep root x) :
    radius≤cap := by
  apply radius_bound route
  intro i used
  have retained : i∈selected out := uncut_selected out (route_ids route used)
  obtain ⟨part⟩ := ReferenceOwnerSeparation.fundamental (tagged out) (selected out)
    (fun j h => (ReferenceMarkedForest.union_fixed out.first out.connected j).mp h) retained
  by_contra high
  have blocked : i∉keep := fun inWalk => high (paid i inWalk)
  exact route_cross route part used (part.constant (fun _ h => uncut_selected out (subset h)) blocked walk)
/-- The max price on the exact recorded owner arm is bounded by the cap
of every competing retained walk between the same endpoints. -/
theorem recovered_radius_le (out : Result) {x : Host out} {item : ReferenceOwners.Item out}
    (read : (ReferenceOwners.recover out).get x=some item) {cap : ℝ≥0} {keep : List (EdgeId out)}
    (subset : keep⊆ReferenceOwners.uncut out) (paid : ∀ id∈keep,((reduced out).get id).weight≤cap)
    (walk : Walk (tagged out) keep (ReferenceDetours.pivotHost out item.arm.owner) x) :
    item.radius≤cap := by
  obtain ⟨vs,ids,route⟩ := ReferenceOwners.recovered_paid_route out read
  exact route_minimax out route subset paid walk

theorem reversed {out : Result} {keep : List (EdgeId out)} {x y : Host out}
    (path : Walk (tagged out) keep x y) : Walk (tagged out) keep y x := by
  apply Kruskal.reverse_path (r := TruncatedPrim.arc (tagged out) keep) ?_ path
  rintro a b ⟨⟨id,face⟩,kept,rfl,rfl⟩
  exact ⟨(id,!face),kept,by cases face <;> rfl,by cases face <;> rfl⟩

/-- The computed owner equals the actual pivot at the start of any retained
walk reaching the host. -/
theorem recovered_owner (out : Result) {x v : Host out} {item : ReferenceOwners.Item out}
    (read : (ReferenceOwners.recover out).get x=some item)
    (pivot : ReferenceCorridors.pivotBits out v=true)
    (walk : Walk (tagged out) (ReferenceOwners.uncut out) v x) :
    ReferenceDetours.pivotHost out item.arm.owner=v := by
  obtain ⟨vs,ids,route⟩ := ReferenceOwners.recovered_paid_route out read
  have ownerWalk := TruncatedPrim.widen (route_ids route) (route_walk route)
  have marked : ReferenceCorridors.pivotBits out (ReferenceDetours.pivotHost out item.arm.owner)=true :=
    (ReferenceCorridors.pivot_at out _).mpr
      ((ReferenceDetours.pivot_host_site out _).symm ▸ ReferenceDetours.pivot_mem out _)
  exact ReferenceOwnerSeparation.pivots_unique out _ _ marked pivot (ownerWalk.append (reversed walk))

/-- Price of the actual selected corridor cut bounds both corresponding
stored owner radii, with their exact recovered pivots identified. -/
theorem cut_radii (out : Result) {cut} (emitted : cut∈ReferenceCorridors.compile out) :
    ∃ left right : ReferenceOwners.Item out,
      (ReferenceOwners.recover out).get (tail (tagged out) cut.edge)=some left ∧
      (ReferenceOwners.recover out).get (head (tagged out) cut.edge)=some right ∧
      ReferenceDetours.pivotHost out left.arm.owner=cut.upper ∧
      ReferenceDetours.pivotHost out right.arm.owner=cut.lower ∧
      left.radius≤ReferenceCorridors.price out cut.edge ∧
      right.radius≤ReferenceCorridors.price out cut.edge := by
  obtain ⟨pm,qm,walkLeft,walkRight⟩ := ReferenceOwnerCoverage.cut_retained_walks out emitted
  obtain ⟨left,readLeft⟩ := ReferenceOwnerCoverage.complete out (tail (tagged out) cut.edge)
  obtain ⟨right,readRight⟩ := ReferenceOwnerCoverage.complete out (head (tagged out) cut.edge)
  have retained : ReferenceOwnerCoverage.belowCut out cut⊆ReferenceOwners.uncut out :=
    fun _ h => (List.mem_filter.mp h).1
  have pays : ∀ id∈ReferenceOwnerCoverage.belowCut out cut,
      ((reduced out).get id).weight≤ReferenceCorridors.price out cut.edge :=
    fun _ h => decide_eq_true_eq.mp (List.mem_filter.mp h).2
  have ownerLeft := recovered_owner out readLeft pm (TruncatedPrim.widen retained walkLeft)
  have ownerRight := recovered_owner out readRight qm (TruncatedPrim.widen retained walkRight)
  exact ⟨left,right,readLeft,readRight,ownerLeft,ownerRight,
    recovered_radius_le out readLeft retained pays (ownerLeft.symm ▸ walkLeft),
    recovered_radius_le out readRight retained pays (ownerRight.symm ▸ walkRight)⟩

end UndirectedSSSP.ReferenceOwnerRadii
