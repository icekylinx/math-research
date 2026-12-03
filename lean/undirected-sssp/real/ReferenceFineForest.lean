import ReferenceFineSelection
import ReferenceRadialMST

/-! Identify the actual postorder fine marks on the retained radial owner
tree and undo the identification after the handled minimum spanning pass. -/

noncomputable section

namespace UndirectedSSSP.ReferenceFineForest

open scoped NNReal
open OriginalOutput (Edge)
open ReferenceDetours (Host)
open ReferenceRadialAuxiliary (ReducedId compile project projectRow)
open ReferenceFineSelection (Site)
open ReferenceMarkedForest (initialName initialNumber firstGraph)
open TruncatedPrim (Walk Dart tail head)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

abbrev ArmIndex (out : Result) := Fin (ReferenceOwners.uncut out).length

/-- Only the retained owner arms are used to choose the fine forest.
The vector still names their actual auxiliary IDs via `armSlot`. -/
def treeRows (out : Result) : OriginalSSSP.Edges (out.reference.index.size+1) (ReferenceOwners.uncut out).length :=
  (ReferenceRadialAuxiliary.armRows out).map (projectRow out)

private theorem tree_read (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost) (j : ArmIndex out) :
    (compile out eta positive).get (ReferenceFineSelection.armSlot out eta positive j) =
      (treeRows out).get j := by
  rw [compile,ReferenceFineSelection.armSlot,
    ReferenceRadialAuxiliary.auxiliary_arm_row out eta (ReferenceDetourIndex.price out positive) j]
  exact (Vector.getElem_map _ j.isLt).symm

private theorem tree_walk (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    {a b : Site out} (route : Walk (ReferenceFineSelection.graph out eta positive)
      (ReferenceFineSelection.kept out eta positive) a b) :
    Walk (ReferenceMarkedForest.graph (treeRows out)) (List.finRange _) a b := by
  induction route with
  | nil => exact .nil _
  | @cons x y z step _ ih =>
    obtain ⟨⟨i,rev⟩,kept,src,dst⟩ := step
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp kept
    refine .cons ⟨(j,rev),List.mem_finRange _,?_,?_⟩ ih
    · cases rev
      · change ((compile out eta positive).get (ReferenceFineSelection.armSlot out eta positive j)).left = x at src
        change ((treeRows out).get j).left=x
        rwa [tree_read] at src
      · change ((compile out eta positive).get (ReferenceFineSelection.armSlot out eta positive j)).right = x at src
        change ((treeRows out).get j).right=x
        rwa [tree_read] at src
    · cases rev
      · change ((compile out eta positive).get (ReferenceFineSelection.armSlot out eta positive j)).right = y at dst
        change ((treeRows out).get j).right=y
        rwa [tree_read] at dst
      · change ((compile out eta positive).get (ReferenceFineSelection.armSlot out eta positive j)).left = y at dst
        change ((treeRows out).get j).left=y
        rwa [tree_read] at dst

private def unused (out : Result) : Site out → Bool := Fin.cases false (ReferenceCorridors.pivotBits out)

def marked (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Site out) : Bool :=
  (ReferenceFineSelection.select out eta positive limit nonzero).bits.get x || unused out x

theorem source_marked (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) : marked out eta positive limit nonzero 0=true := by
  have yes := (ReferenceFineSelection.select out eta positive limit nonzero).source
  simp only [marked,show (ReferenceFineSelection.select out eta positive limit nonzero).bits.get 0 = true from yes,
    Bool.true_or]

private theorem unmarked_reached (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) {x : Site out} (actual : marked out eta positive limit nonzero x≠true) :
    Walk (ReferenceMarkedForest.graph (treeRows out)) (List.finRange _) 0 x := by
  cases x using Fin.cases with
  | zero => exact .nil _
  | succ h =>
    have real : ReferenceCorridors.pivotBits out h≠true := by
      intro removed
      apply actual
      simp [marked,unused,removed]
    have same : project out h=h.succ := by simp [project,real]
    rw [← same]
    exact tree_walk out eta positive (ReferenceFineSelection.reaches out eta positive h)

private theorem quotient_walk {N M Q : Nat} {W : Type*} {G : TruncatedPrim.Graph N M W}
    (name : Fin N → Fin Q) {ids : List (Fin M)} {a b : Fin N} (path : Walk G ids a b) :
    Walk (TruncatedPrim.quotient G name) ids (name a) (name b) := by
  induction path with
  | nil => exact .nil _
  | cons arc _ ih =>
    obtain ⟨⟨i,face⟩,keep,s,t⟩ := arc
    exact .cons ⟨(i,face),keep,by cases face <;> exact congrArg name s,
      by cases face <;> exact congrArg name t⟩ ih

private theorem connected_from {N M : Nat} {W : Type*} (G : TruncatedPrim.Graph N M W) (root : Fin N)
    (reaches : ∀ x, Walk G (List.finRange _) root x) : TruncatedPrim.Connected G := by
  intro S inside proper
  obtain ⟨a,aIn⟩ := inside
  have missing : ∃ b, b∉S := by
    by_contra! all
    exact proper (Finset.eq_univ_iff_forall.mpr all)
  obtain ⟨b,bOut⟩ := missing
  have across {u v : Fin N} (path : Walk G (List.finRange _) u v) :
      u∈S → v∉S → ∃ d, TruncatedPrim.eligible G S d := by
    induction path with
    | nil => exact fun yes no => (no yes).elim
    | @cons x y z arc _ ih =>
      intro here outside
      by_cases next : y∈S
      · exact ih next outside
      · obtain ⟨d,_,src,dst⟩ := arc
        exact ⟨d,src.symm ▸ here,dst.symm ▸ next⟩
  by_cases atRoot : root∈S
  · exact across (reaches b) atRoot bOut
  · have reversed : Walk G (List.finRange _) a root := by
      apply Kruskal.reverse_path (r := TruncatedPrim.arc G (List.finRange _)) ?_ (reaches a)
      rintro x y ⟨⟨i,face⟩,kept,rfl,rfl⟩
      exact ⟨(i,!face),kept,by cases face <;> rfl,by cases face <;> rfl⟩
    exact across reversed aIn atRoot

theorem connected (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) :
    TruncatedPrim.Connected (firstGraph (treeRows out) (marked out eta positive limit nonzero) 0) := by
  let marks := marked out eta positive limit nonzero
  let name := initialNumber marks 0
  apply connected_from _ (name 0)
  intro x
  obtain ⟨site,rfl⟩ := ReferenceMarkedForest.number_surjective (initialName marks 0) x
  by_cases seen : marks site=true
  · have same : name site = name 0 := by
      apply (ReferenceMarkedForest.number_eq (initialName marks 0) site 0).mpr
      simp [initialName,seen]
    change Walk _ _ (name 0) (name site)
    rw [same]
    exact .nil _
  · exact quotient_walk name (unmarked_reached out eta positive limit nonzero seen)

/-- Original owner-tree indices selected by the handled MST on the fine
mark identification. The support vector and the edge prices are unchanged. -/
def choose (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) :=
  HandledPrimMST.four (firstGraph (treeRows out) (marked out eta positive limit nonzero) 0)
    (connected out eta positive limit nonzero)

theorem reaches_mark (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Site out) :
    ∃ f, marked out eta positive limit nonzero f = true ∧
      Walk (ReferenceMarkedForest.graph (treeRows out)) (choose out eta positive limit nonzero).kept x f := by
  let marks := marked out eta positive limit nonzero
  let Q := firstGraph (treeRows out) marks 0
  exact ReferenceMarkedForest.stops_at_mark (treeRows out) marks 0
    (source_marked out eta positive limit nonzero)
    (HandledPrimMST.spanning Q (connected out eta positive limit nonzero)
      (initialNumber marks 0 x) (initialNumber marks 0 0)) rfl x rfl

/-- Undo the contraction with one traversal seeded by the separate fine
marks. The selected original fine-arm IDs remain available for every site. -/
def discover (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) :=
  ReferenceMarkedForest.recover (treeRows out) (choose out eta positive limit nonzero).kept
    (marked out eta positive limit nonzero)

theorem discovery_complete (out : Result) (eta : ℝ≥0) (positive : ∀ i, 0 < (es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Site out) :
    ∃ item ∈ (discover out eta positive limit nonzero).items, item.record.site=x :=
  ReferenceMarkedForest.recovery_complete _ _ _ (reaches_mark out eta positive limit nonzero) x

end UndirectedSSSP.ReferenceFineForest
