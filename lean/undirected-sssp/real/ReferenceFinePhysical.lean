import ReferenceFineRefinement

/-! Every numerical edge of the assembled auxiliary graph has a replacement
on the owner tree at its own price. Apply the cut of an actual fine owner to
these paths, including radial edges between two different tree branches. -/
noncomputable section
namespace UndirectedSSSP.ReferenceFinePhysical

open scoped NNReal
open OriginalOutput (Incident OriginalWalk)
open ReferenceDetours (Host)
open ReferenceFineForest (treeRows choose marked ArmIndex)
open ReferenceFineSelection (Site)
open ReferenceFineRefinement (priceAt priceAt_trail)
open ReferenceRadialAuxiliary (compile project projectRow)
open ReferenceRadialMST (ArmArc)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x = true → g.stage.hard.get x = true}
local notation "Result" => ReferencePivots.Result g included

abbrev Below (out : Result) (bound : ℝ≥0) (x y : Site out) :=
  ∃ j : ArmIndex out, ((treeRows out).get j).weight ≤ bound ∧
    Incident (OriginalSSSP.Graph (treeRows out)) j x ((treeRows out).get j).weight y

theorem literal (out : Result) (j : ArmIndex out) :
    (treeRows out).get j = projectRow out
      ((HostReferencePairs.reduce out.reference.edges).get ((ReferenceOwners.uncut out).get j)) := by
  unfold treeRows ReferenceRadialAuxiliary.armRows
  rw [show (Vector.map (projectRow out) _).get j = _ from Vector.getElem_map _ j.isLt,Vector.getElem_map]
  rfl

private theorem below_arm (out : Result) {bound : ℝ≥0} {x y : Site out} (edge : ArmArc out bound x y) :
    Below out bound x y := by
  obtain ⟨⟨i,rev⟩,retained,cheap,rfl,rfl⟩ := edge
  obtain ⟨v,hv,atIndex⟩ := List.mem_iff_getElem.mp retained
  let j : ArmIndex out := ⟨v,hv⟩
  have atSlot : (ReferenceOwners.uncut out).get j = i := atIndex
  refine ⟨j,?_,(treeRows out).get j,rfl,rfl,?_⟩
  · rwa [literal,atSlot]
  · rw [literal,atSlot]
    cases rev
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem replacement (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (id : Fin (compile out eta positive).size) :
    let e := (compile out eta positive).get id
    Bottleneck.Path (Below out e.weight) e.left e.right := by
  let det := ReferenceDetourIndex.price out positive
  let chosen := ReferenceRadialAuxiliary.select out eta det
  cases id using Fin.addCases with
  | left j =>
    have result := ReferenceRadialMST.radial_replacement out eta det j
    dsimp only
    rw [compile,ReferenceRadialAuxiliary.auxiliary_radial_row]
    exact result.mono (fun arc => below_arm out arc)
  | right j =>
    dsimp only
    rw [compile,ReferenceRadialAuxiliary.auxiliary_arm_row]
    have row : projectRow out ((ReferenceRadialAuxiliary.armRows out).get j) = (treeRows out).get j :=
      (Vector.getElem_map _ j.isLt).symm
    rw [row]
    let e := (treeRows out).get j
    exact .cons ⟨j,le_rfl,e,rfl,rfl,.inl ⟨rfl,rfl⟩⟩ (.nil _)

private theorem reverse {out : Result} {b : ℝ≥0} {x y : Site out} (path : Bottleneck.Path (Below out b) x y) :
    Bottleneck.Path (Below out b) y x := by
  exact Kruskal.reverse_path (fun ⟨j,pay,inc⟩ => ⟨j,pay,inc.reverse⟩) path

theorem crossing (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) (id : Fin (compile out eta positive).size) :
    let e := (compile out eta positive).get id
    let entry := priceAt out eta positive limit nonzero
    (entry e.left).item.host ≠ (entry e.right).item.host →
      (entry e.left).radius ≤ e.weight ∧ (entry e.right).radius ≤ e.weight := by
  intro e entry different
  obtain ⟨lx,_,_,left,ls⟩ := priceAt_trail out eta positive limit nonzero e.left
  obtain ⟨rx,_,_,right,rs⟩ := priceAt_trail out eta positive limit nonzero e.right
  have path := replacement out eta positive id
  change Bottleneck.Path (Below out e.weight) e.left e.right at path
  rw [←lx,←rx] at path
  have conn := ReferenceFineForest.connected out eta positive limit nonzero
  exact ⟨ReferenceFineMinimax.crossing_radius conn left right ls different path,
    ReferenceFineMinimax.crossing_radius conn right left rs (Ne.symm different) (reverse path)⟩


private theorem lift_walk (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {a b : Site out} {cost : ℝ≥0} (walk : OriginalWalk (OriginalSSSP.Graph (treeRows out)) a b cost) :
    OriginalWalk (OriginalSSSP.Graph (compile out eta positive)) a b cost := by
  induction walk with
  | nil => exact .nil
  | @snoc x y p w id prior inc _ ih =>
    obtain ⟨e,read,price,ends⟩ := inc
    have actual : (treeRows out).get id = e := Option.some.inj read
    apply OriginalOutput.Walk.snoc (id := ReferenceFineSelection.armSlot out eta positive id) ih _ trivial
    exact ⟨e,congrArg some ((ReferenceFineForest.tree_read out eta positive id).trans actual),price,ends⟩

private theorem walk_path (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {a b : Site out} {cost : ℝ≥0} (walk : OriginalWalk (OriginalSSSP.Graph (compile out eta positive)) a b cost) :
    Bottleneck.Path (Below out cost) a b := by
  induction walk with
  | nil => exact .nil _
  | @snoc x y p w id prior inc _ ih =>
    obtain ⟨e,read,price,ends⟩ := inc
    have actual : (compile out eta positive).get id = e := Option.some.inj read
    have paid := replacement out eta positive id
    dsimp only at paid
    rw [actual,price] at paid
    have step : Bottleneck.Path (Below out w) x y := by
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact paid
      · exact reverse paid
    exact (ih.mono (fun ⟨j,h,row⟩ => ⟨j,h.trans (le_add_of_nonneg_right zero_le),row⟩)).append
      (step.mono (fun ⟨j,h,row⟩ => ⟨j,h.trans (le_add_of_nonneg_left zero_le),row⟩))

theorem walk_radius (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) {x : Site out} {cost : ℝ≥0}
    (walk : OriginalWalk (OriginalSSSP.Graph (compile out eta positive)) 0 x cost) :
    (priceAt out eta positive limit nonzero x).radius ≤ cost := by
  obtain ⟨site,_,_,trail,simple⟩ := priceAt_trail out eta positive limit nonzero x
  apply ReferenceFineMinimax.route_radius_le (ReferenceFineForest.connected out eta positive limit nonzero)
    trail simple (ReferenceFineForest.source_marked out eta positive limit nonzero)
  rw [site]
  exact reverse (walk_path out eta positive walk)

section Assembly

def owner (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) (x : Site out) : Site out := (priceAt out eta positive limit nonzero x).item.host

/-- The dense names in the bare quotient refer to actual fine forest roots. -/
def index (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) := ReferenceMarkedForest.dense (owner out eta positive limit nonzero)

theorem owner_marked (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) (x : Site out) :
    marked out eta positive limit nonzero (owner out eta positive limit nonzero x) = true := by
  obtain ⟨_,_,_,trail,_⟩ := priceAt_trail out eta positive limit nonzero x
  exact trail.marked

theorem at_mark (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) {x : Site out} (h : marked out eta positive limit nonzero x = true) :
    owner out eta positive limit nonzero x = x := by
  obtain ⟨site,_,_,trail,_⟩ := priceAt_trail out eta positive limit nonzero x
  obtain ⟨rest,head⟩ := trail.head
  rw [site] at head
  exact (trail.in_owner (by rw [head]; exact List.mem_cons_self) h).symm

def fine (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0 < limit) (width : Nat)
    (depth : ∀ x, (priceAt out eta positive limit nonzero x).item.record.depth ≤ width) :
    ReferenceFineArms.Fine (compile out eta positive) 0 (index out eta positive limit nonzero).size width where
  host := ReferenceMarkedForest.number (owner out eta positive limit nonzero)
  mark := (index out eta positive limit nonzero).roots.get
  source_mark := (ReferenceMarkedForest.number_rep _ _).trans
    (at_mark out eta positive limit nonzero (ReferenceFineForest.source_marked out eta positive limit nonzero))
  length x := (priceAt out eta positive limit nonzero x).length
  radius x := (priceAt out eta positive limit nonzero x).radius
  walk x := by
    obtain ⟨site,_,_,trail,_⟩ := priceAt_trail out eta positive limit nonzero x
    rw [show (index out eta positive limit nonzero).roots.get _ = _ from ReferenceMarkedForest.number_rep _ _]
    have path := lift_walk out eta positive trail.walk
    rw [site] at path
    exact path
  length_le x := by
    obtain ⟨_,_,_,trail,_⟩ := priceAt_trail out eta positive limit nonzero x
    exact trail.length_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast depth x) zero_le)
  crossing id different := crossing out eta positive limit nonzero id
    (fun eq => different ((ReferenceMarkedForest.number_eq _ _ _).mpr eq))
  radius_le := walk_radius out eta positive limit nonzero

end Assembly
end UndirectedSSSP.ReferenceFinePhysical
