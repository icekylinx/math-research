import NativeRetimePayment
import NativeGraftAtomContainers
import NativeBufferedScaleRead

/-! Read the physical units of a selected local atom from its own
subtree of the calibrated combined source. The double contraction in
the installed local clock and the positive combined-source view erase
exactly the same forks, including when the actual atom cap is zero. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeInnerScaleAlignment
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric)
open NativeCappedForest (ClockTree cap)
open NativeAtomMerges (contract)
open NativeRetimePayment (Fits)
open NativeScaleDivergence (Aligned)
open NativeGraftPositiveScale (view)
variable {n m : Nat} {I : Type*}

def widths : Tree n I Metric→ClockTree
  | .leaf _ => .vertex false
  | .join l e r => .join (widths l) e.height.height (widths r)

theorem fitted {t : Tree n I Metric} {u : Tree n I ℝ} (aligned : Aligned t u) :
    Fits (widths t) (u.erase (fun _ => false)) := by
  induction aligned with
  | leaf => exact .leaf _
  | join _ _ lo hi _ _ il ir => exact .join lo hi il ir

private theorem opened {l r : ClockTree} {h : ℝ} (positive : 0<h) :
    contract (.join l h r)=.join (contract l) h (contract r) := by
  unfold contract
  rw [NativeAtomMerges.view,dite_eq_left positive]
  rfl

private theorem shut {l r : ClockTree} {h : ℝ} (closed : ¬0<h) :
    contract (.join l h r)=.vertex false := by
  unfold contract
  rw [NativeAtomMerges.view,dite_eq_right closed]

theorem topology (name : Fin n→Fin m) (fee : Link n I ℝ→ℝ≥0) (roof : ℝ) (t : Tree n I ℝ) :
    widths (view (NativeGraftSourceMap.map name fee (fun z => min z.height roof) t))=
      contract (cap roof (contract (t.erase (fun _ => false)))) := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    change widths (view (.join _ (NativeGraftSourceMap.edge name fee (fun z => min z.height roof) e) _))=
      contract (cap roof (contract (.join _ e.height _)))
    rw [view]
    by_cases live : 0<e.height
    · rw [opened live,cap]
      by_cases openRoof : 0<roof
      · have hi : 0<min e.height roof := lt_min live openRoof
        rw [dite_eq_left (show 0<(NativeGraftSourceMap.edge name fee (fun z => min z.height roof) e).height from hi),
          opened (lt_min openRoof live)]
        change MarkTree.Tree.join (widths _) (min e.height roof) (widths _)=_
        rw [il,ir,min_comm e.height roof]
      · have flat : ¬0<min e.height roof := fun h => openRoof (h.trans_le (min_le_right ..))
        rw [dite_eq_right (show ¬0<(NativeGraftSourceMap.edge name fee (fun z => min z.height roof) e).height from flat),
          shut (fun h => openRoof (h.trans_le (min_le_left ..)))]
        rfl
    · have flat : ¬0<min e.height roof := fun h => live (h.trans_le (min_le_left ..))
      rw [dite_eq_right (show ¬0<(NativeGraftSourceMap.edge name fee (fun z => min z.height roof) e).height from flat),shut live]
      rfl

open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Entry)
variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit p idx ε)
local notation "shape" => NativeGraftInnerSources.shape e

theorem original : widths (view shape)=e.out.clock.tree := by
  rcases e with ⟨r,t,stored,o,proper⟩
  subst o
  let o := NativeVariableClocks.build q limit p idx r t stored ε
  let c := o.base
  let tree := NativeAtomRoot.tree c.cache
  have sort : contract (tree.erase NativeBaseCuts.mark)=c.tree :=
    (congrArg contract (NativeAtomRoot.erased c.cache)).symm.trans (c.cache.tree.trans c.tree_exact.symm)
  unfold NativeGraftInnerSources.shape NativeAtomReserves.fee
  rw [topology]
  change contract (cap (o.value:ℝ) (contract (tree.erase NativeBaseCuts.mark)))=o.clock.tree
  rw [sort]
  rfl

theorem installed {clock} (aligned : Aligned (view shape) clock) :
    Fits e.out.clock.tree (clock.erase (fun _ => false)) := by
  rw [←original e]
  exact fitted aligned

end UndirectedSSSP.NativeInnerScaleAlignment
