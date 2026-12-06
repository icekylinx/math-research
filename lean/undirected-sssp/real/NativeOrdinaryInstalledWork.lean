import NativeOrdinaryService

/-! The installed ordinary metric selects all adjacent quotes in at most
ten inspected registered rows per original local vertex. Its prefix pass
performs at most five additions and writes per original local vertex. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryInstalledWork
open scoped NNReal
set_option quotPrecheck false
set_option maxHeartbeats 140000

variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0)
  (conn : TruncatedPrim.Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat)
  (pos : 0<C) (qp : 0<q) (span : NativeOrdinarySpanningHeader.Spans es q)
local notation "metric" => NativeOrdinaryBoundaryMetric.build es q conn s j C pos qp span

theorem work :
    (∑i,(metric).inspected.get i)≤10*n ∧ (NativeMixedItineraryMetric.run (metric).fees).additions≤5*n ∧
      (NativeMixedItineraryMetric.run (metric).fees).writes≤5*n := by
  let t := metric
  let k := (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
  have scan : (∑i,t.inspected.get i)≤10*n :=
    t.scan_bound.trans (NativeClippedBoundaryTape.count es q conn s j C pos qp)
  let numbering : Fin (t.length+1) ≃ Fin k := ⟨t.names.get,t.pos,t.located,t.inverse⟩
  have sz : t.length+1=k := by simpa only [Fintype.card_fin] using Fintype.card_congr numbering
  have small : k≤4*n+n := by
    have inj : Function.Injective (NativeSubatomPositiveRoutes.rep es conn s j) := fun a b eq =>
      (NativeSubatomPositiveRoutes.owner es conn s j a).symm.trans
        ((congrArg (NativeSubatomZeroNames.cell es conn s j) eq).trans (NativeSubatomPositiveRoutes.owner es conn s j b))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  obtain ⟨plus,writes⟩ := NativeMixedItineraryMetric.work t.fees
  exact ⟨scan,plus.le.trans (by omega),writes.le.trans (by omega)⟩

end UndirectedSSSP.NativeOrdinaryInstalledWork
