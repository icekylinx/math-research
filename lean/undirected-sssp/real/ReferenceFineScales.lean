import ReferenceFineDepth
import ReferenceRadialPipeline
import ReferenceSparseCosts
import ReferenceWideRoots

/-! Concrete dense bare quotient of the radial auxiliary graph. The price
vector uses one lifted value at each fine root and the measured final arm
of each site. The separate coarse pivot slots are explicitly counted. -/
noncomputable section

namespace UndirectedSSSP.ReferenceFineScales
open scoped NNReal
open ReferenceFineSelection (Site)
open ReferenceRadialAuxiliary (compile project)
open ReferenceFinePhysical (index owner)
open ReferenceRadialNamed (physicalJ)
open ReferenceDetours (Host)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v, OriginalMarks.selected p v=true → g.stage.hard.get v=true}
local notation "Result" => ReferencePivots.Result g included

def fine (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit) :
    ReferenceFineArms.Fine (compile out eta positive) 0 (index out eta positive limit nonzero).size limit :=
  ReferenceFinePhysical.fine out eta positive limit nonzero limit
    (fun x => (ReferenceFineDepth.depth_lt out eta positive limit nonzero x).le)

theorem dense_count (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit) :
    (index out eta positive limit nonzero).size ≤ 1+(n+1)/limit+out.selection.pivots.length := by
  let names := owner out eta positive limit nonzero
  let ix := index out eta positive limit nonzero
  let post := ReferenceSparseCosts.fineMarks out eta positive limit nonzero
  let coarse := Finset.univ.filter (fun h : Host out => ReferenceCorridors.pivotBits out h=true)
  let extra := coarse.image Fin.succ
  have pc : coarse.card ≤ out.selection.pivots.length := by
    obtain h := Finset.card_le_card_of_injOn (s:=coarse) (t:=out.selection.pivots.toFinset)
      (HostReference.site out.reference.index)
      (fun h hmem => List.mem_toFinset.mpr ((ReferenceCorridors.pivot_at out h).mp (Finset.mem_filter.mp hmem).2))
      out.reference.index.unique.injOn
    exact h.trans (List.toFinset_card_le _)
  have includedRoots (i : Fin ix.size) : ix.roots.get i ∈ post ∪ extra := by
    obtain ⟨x,rfl⟩ := ReferenceMarkedForest.number_surjective names i
    rw [show ix.roots.get _ = names x from ReferenceMarkedForest.number_rep names x]
    have root := ReferenceFinePhysical.owner_marked out eta positive limit nonzero x
    unfold ReferenceFineForest.marked at root
    rw [Bool.or_eq_true] at root
    rcases root with a | b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
    · apply Finset.mem_union_right
      change (Fin.cases (motive := fun _ => Bool) false (ReferenceCorridors.pivotBits out)) (names x)=true at b
      generalize names x = z at b ⊢
      cases z using Fin.cases with
      | zero => contradiction
      | succ h => exact Finset.mem_image.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩,rfl⟩
  have count := Finset.card_le_card_of_injOn (s:=Finset.univ) ix.roots.get (fun i _ => includedRoots i) ix.unique.injOn
  rw [Finset.card_univ,Fintype.card_fin] at count
  exact count.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (ReferenceSparseCosts.fine_marks_original out eta positive limit nonzero) (Finset.card_image_le.trans pc)))

/-- Fetch a price only for hard slots represented in the physical reference. -/
def prices (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit) :
    Vector ℝ≥0 n :=
  let upper := (fine out eta positive limit nonzero).upper
  Vector.ofFn (fun x => if hard : g.stage.hard.get x=true then
    upper.get (project out (HostReference.address out.reference.index x hard)) else 0)

def radii (out : Result) : Vector ℝ≥0 n :=
  let arms := ReferenceRadialArms.prices out
  Vector.ofFn (fun x => if hard : g.stage.hard.get x=true then
    (arms.get (HostReference.address out.reference.index x hard)).radius else 0)

theorem approximates (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost)
    (limit : Nat) (nonzero : 0<limit) (x : Fin n) :
    let J := physicalJ out eta positive x
    let A := (prices out eta positive limit nonzero).get x
    J ≤ A ∧ A ≤ (3*(limit:ℝ≥0)+1)*J := by
  unfold prices physicalJ
  rw [show (Vector.ofFn _).get x = _ from Vector.getElem_ofFn x.isLt]
  split
  · exact ReferenceFineArms.radial_bounds out eta positive (fine out eta positive limit nonzero) _
  · simp

theorem links (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
    (x : Host out) :
    let f := fine out eta positive limit nonzero
    let root := max (f.lifted.get (f.host (project out x))) ((ReferenceRadialArms.prices out).get x).radius
    root ≤ f.upper.get (project out x) ∧ f.upper.get (project out x) ≤ ((limit:ℝ≥0)+1)*root :=
  ReferenceFineArms.radial_scale out eta positive (fine out eta positive limit nonzero) x
    (ReferenceFineRefinement.refines out eta positive limit nonzero x)

end UndirectedSSSP.ReferenceFineScales
