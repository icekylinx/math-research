import NativeBaseForest
import NativeBodyMemory
import CompleteNativeGrid

/-! Positive original costs give actual positive widths for every old
base-case job, including a component formed solely by a host wake. -/

noncomputable section

namespace UndirectedSSSP.NativeBaseWidths

open scoped NNReal
open NativeMergeHierarchy (Tree Link State)
open CompleteNativeGrid (PositiveWidths)
open NativeDemandWords (Request)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)

private theorem wake_soft {w : NativeRoles.Wake n} (mem : w ∈ NativeRoles.wakes (NativeRoles.table g)) :
    g.stage.hard.get w.guest = false := by
  obtain ⟨u,_,made⟩ := List.mem_filterMap.mp mem
  dsimp only at made
  split at made
  · contradiction
  · rename_i soft
    cases Option.some.inj made
    simpa only [NativeRoles.table_read,Bool.not_eq_true] using soft

theorem link_positive (pos : ∀ i, 0<(es i).cost) (ε : ℝ) (ep : 0<ε) (factor : ℝ≥0) (e : Request es)
    (gen : e.Generated factor (NativeRoles.table g)) : 0<(NativeBaseForest.link g ε factor e).height := by
  suffices positive : 0<NativeDemandWords.support g ε factor e by
    change 0<ε*(_ : ℝ)/5
    positivity
  cases e with
  | original ord op =>
    simp only [NativeDemandWords.support,NativeDelays.operation,NativeDelays.row_support]
    have weight : 0<((HardeningPipeline.edges es).get op.id).weight := by
      simpa only [HardeningPipeline.edges_get] using pos op.id
    exact (add_pos_of_nonneg_of_pos zero_le weight).trans_le (le_add_of_nonneg_right zero_le)
  | host w =>
    have h := NativeBodyMemory.radius_positive_of_soft g pos w.guest (wake_soft g gen)
    simp only [NativeBodyMemory.radius] at h
    simp only [NativeDemandWords.support,NativeDelays.hook,NativeRoles.table_read]
    exact add_pos (by exact_mod_cast h) (by exact_mod_cast h)

private theorem erase_positive {j : Nat} {I : Type*} (t : Tree j I ℝ)
    (all : ∀ e∈t.links,0<e.height) : PositiveWidths (t.erase NativeBaseCuts.mark) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨all e List.mem_cons_self,il (fun f m => all _ (List.mem_cons_of_mem _ (List.mem_append_left _ m))),
      ir (fun f m => all _ (List.mem_cons_of_mem _ (List.mem_append_right _ m)))⟩

theorem positive (pos : ∀ i, 0<(es i).cost) (ε : ℝ) (ep : 0<ε) (factor : ℝ≥0) (r : Nat) :
    PositiveWidths (NativeBaseForest.trees g ε factor r) := by
  unfold NativeBaseForest.trees NativeBaseCuts.family
  split
  · rename_i h
    cases read : (NativeBaseForest.build g ε factor).trees.get ⟨r,h⟩ with
    | none => trivial
    | some t =>
      apply erase_positive t
      intro e mem
      have inForest := (NativeMergeHierarchy.mem_forest _ t).2 ⟨_,read⟩
      have written := NativeMergeHierarchy.forest_link (NativeBaseForest.ordered g ε factor) inForest mem
      obtain ⟨d,found,rfl⟩ := List.mem_map.1 ((NativeBaseForest.order_perm g ε factor).mem_iff.1 written)
      exact link_positive g pos ε ep factor d ((NativeBaseForest.demands_exact g factor d).1 found)
  · trivial

end UndirectedSSSP.NativeBaseWidths
