import ReferenceRadialTree
import ReferenceFineArms

/-! The input tree for postorder fine marking is the specific uncut
owner-arm tree on the auxiliary radial graph's reachable component. -/

noncomputable section

namespace UndirectedSSSP.ReferenceFineSelection

open scoped NNReal
open OriginalOutput (Edge)
open ReferenceDetours (Host)
open ReferenceRadialAuxiliary (ReducedId compile project projectRow)
open ReferenceOwners (PaidRoute)
open TruncatedPrim (Walk Dart tail head)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included
private abbrev reduced (out : Result) := HostReferencePairs.reduce out.reference.edges

private abbrev paidRows (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) :=
  (ReferenceRadialAuxiliary.select out eta (ReferenceDetourIndex.price out positive)).count

abbrev AuxId (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) :=
  Fin (paidRows out eta positive + (ReferenceOwners.uncut out).length)

def armSlot (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (j : Fin (ReferenceOwners.uncut out).length) : AuxId out eta positive :=
  j.natAdd (paidRows out eta positive)

/-- Kept slots are the tail segment of the original auxiliary edge vector. -/
def kept (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) :
    List (AuxId out eta positive) :=
  (List.finRange (ReferenceOwners.uncut out).length).map (armSlot out eta positive)

def graph (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) :=
  ReferenceMarkedForest.graph (compile out eta positive)

private theorem arm_read (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (j : Fin (ReferenceOwners.uncut out).length) :
    (compile out eta positive).get (armSlot out eta positive j) =
      projectRow out ((reduced out).get (ReferenceOwners.uncut out)[j.val]) := by
  rw [compile,armSlot,ReferenceRadialAuxiliary.auxiliary_arm_row out eta (ReferenceDetourIndex.price out positive) j]
  unfold ReferenceRadialAuxiliary.armRows
  rw [show (_ : Vector (Edge (Host out) ℝ≥0) (ReferenceOwners.uncut out).length).get j = _
    from Vector.getElem_map _ j.isLt]
  rfl

private theorem arm_step (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {x y : Host out} {id : ReducedId out} (found : (y,id) ∈ ReferenceOwners.adjacency out x) :
    TruncatedPrim.arc (graph out eta positive) (kept out eta positive) (project out x) (project out y) := by
  obtain ⟨⟨row,read,_,ends⟩,keptId,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp found
  have same := Option.some.inj read
  subst row
  obtain ⟨i,valid,foundId⟩ := List.mem_iff_getElem.mp keptId
  let j : Fin (ReferenceOwners.uncut out).length := ⟨i,valid⟩
  let z := armSlot out eta positive j
  have slot : z ∈ kept out eta positive :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have identical := arm_read out eta positive j
  change _ = projectRow out ((reduced out).get (ReferenceOwners.uncut out)[i]) at identical
  rw [foundId] at identical
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · refine ⟨(z,false),slot,?_,?_⟩
    · change ((compile out eta positive).get z).left = project out x
      rw [identical]
      exact congrArg (project out) first
    · change ((compile out eta positive).get z).right = project out y
      rw [identical]
      exact congrArg (project out) second
  · refine ⟨(z,true),slot,?_,?_⟩
    · change ((compile out eta positive).get z).right = project out x
      rw [identical]
      exact congrArg (project out) second
    · change ((compile out eta positive).get z).left = project out y
      rw [identical]
      exact congrArg (project out) first

private theorem pay_route (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {root x vs ids radius} (route : PaidRoute out root x vs ids radius) :
    Walk (graph out eta positive) (kept out eta positive) (project out root) (project out x) := by
  induction route with
  | seed => exact .nil _
  | step _ edge _ ih => exact ih.append (.cons (arm_step out eta positive edge) (.nil _))

/-- The retained auxiliary slots connect the identified root to every
physical host image, using its actual earlier uncut owner route. -/
theorem reaches (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) (x : Host out) :
    Walk (graph out eta positive) (kept out eta positive) 0 (project out x) := by
  obtain ⟨_,root,_,_,_,pivot,route,_,_⟩ := ReferenceRadialArms.recorded_arm out x
  have oldRoot : project out root = 0 := by simp [project,pivot]
  rw [← oldRoot]
  exact pay_route out eta positive route


abbrev Site (out : Result) := Fin (out.reference.index.size+1)

/-- The fixed original auxiliary IDs are rooted, preserving parent darts
inside the component reachable from the identified pivot. -/
def rooted (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) :
    MSTTreeBuilder.RootedComponent (graph out eta positive) (kept out eta positive) (0 : Site out) :=
  MSTTreeBuilder.rootedComponent (graph out eta positive) (TruncatedPrim.rows (graph out eta positive))
    (kept out eta positive) 0

theorem rooted_host (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) (x : Host out) :
    project out x ∈ (rooted out eta positive).tree.sites :=
  (rooted out eta positive).covers _ (reaches out eta positive x)

private theorem shape_size {N M : Nat} {W : Type*} {G : TruncatedPrim.Graph N M W} {ids : List (Fin M)}
    {t : MSTTreeBuilder.Named N M} (good : MSTTreeBuilder.Good G ids t) :
    ∀ c s, (AutomaticMarkedMST.shape t c s).size = t.sites.card + c.size + s.size := by
  induction good with
  | vertex v => intro c s; simp [AutomaticMarkedMST.shape,TreeMarks.Forest.size,MSTTreeBuilder.Named.sites]
  | @join l r left right d kept src dst separate ihLeft ihRight =>
    intro c s
    simp only [AutomaticMarkedMST.shape,ihLeft,ihRight,MSTTreeBuilder.Named.sites,
      Finset.card_union_of_disjoint separate,TreeMarks.Forest.size]
    omega

/-- The deterministic fine threshold is run on the actual owner tree.
Unused pivot copies have no occurrence in the rooted shape. -/
def select (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) :
    AutomaticMarkedMST.Selection
      (AutomaticMarkedMST.shape (rooted out eta positive).tree .nil .nil) (0 : Site out) limit :=
  AutomaticMarkedMST.select _ 0 limit nonzero

theorem marks_count (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) :
    (Finset.univ.filter (fun v : Site out => (select out eta positive limit nonzero).bits[v.val]'v.isLt=true)).card ≤
      1 + (rooted out eta positive).tree.sites.card / limit := by
  have cap := (select out eta positive limit nonzero).count
  rw [shape_size (rooted out eta positive).valid] at cap
  simpa only [TreeMarks.Forest.size,Nat.add_zero] using cap

theorem marks_count_ambient (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) :
    (Finset.univ.filter (fun v : Site out => (select out eta positive limit nonzero).bits[v.val]'v.isLt=true)).card ≤
      1 + (out.reference.index.size+1) / limit := by
  refine (marks_count out eta positive limit nonzero).trans (Nat.add_le_add_left (Nat.div_le_div_right ?_) 1)
  exact (Finset.card_le_univ (rooted out eta positive).tree.sites).trans_eq (Fintype.card_fin _)

end UndirectedSSSP.ReferenceFineSelection
