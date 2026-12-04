import NativeLocalSelected
import NativeCenterLegs
import NativeCapRatio

/-! The actual selected local edge has an original numbered physical
leg whose quote is bounded by the capped clock height. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalMetric
open scoped NNReal
open NativeLocalCenters (Link)
open NativeAtomPorts (Atom)
open NativeAtomSnapshot (Raw)
open NativeRoles (Address)
open NativeLocalSelected (Tree Edge)
open NativeCenterLegs (offset points)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
    {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}

theorem paid (c : Raw one ε cap a) (phase : Fin q→ℝ) (C D : ℝ≥0) (eps : 0<ε) (oneD : 1≤D)
    (clock : ∀e∈c.links,|offset phase e.head-offset phase e.tail|≤(C:ℝ)*(e.cost:ℝ))
    (bounds : ∀e∈c.links,(ε/5)*e.cost≤D*cap)
    {r : Fin (q+q)} {t : Tree q} (read : c.state.trees.get r=some t) {e : Edge q} (present : e∈t.links) :
    ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph es) (points g ports phase) e.tail e.head,
      leg.cost≤((((K+C:ℝ≥0):ℝ)*(D:ℝ))/((ε:ℝ)/5))*min e.height (cap:ℝ) := by
  obtain ⟨inside,source,target,height⟩ := NativeLocalSelected.stored c read present
  let row : Link g ports K := c.links[e.id]
  have saved : row∈c.links := List.getElem_mem _
  obtain ⟨leg,quote⟩ := NativeCenterLegs.link phase C row (clock row saved)
  have scaled : e.height=((ε:ℝ)/5)*(row.cost:ℝ) := by
    simpa only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat] using height
  have bounded : e.height≤(D:ℝ)*(cap:ℝ) := by
    rw [height]
    exact_mod_cast bounds row saved
  have positive : (0:ℝ)<ε/5 := div_pos (by exact_mod_cast eps) (by norm_num)
  rw [NNReal.coe_mul] at quote
  have small := NativeCapRatio.leg positive row.cost.coe_nonneg (by exact_mod_cast oneD)
    scaled bounded (K+C).coe_nonneg quote.le
  rw [source,target]
  exact ⟨leg,small⟩

end UndirectedSSSP.NativeLocalMetric
