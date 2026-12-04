import NativeStationRows

/-! Feed actual hard, direct H and terminal H donors back to the
input-numbered output checker at every boundary of the canonical
shortest-path tree. A path may leave and re-enter bodies arbitrarily. -/

noncomputable section
namespace UndirectedSSSP.NativeStationOutput
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeCopiedRows (Copy)
open NativeCopiedSolve (Layout)
open NativeCopiedAdmission (Seen)
open NativeCopiedBoundary (Boundary Choice cache label edges)
open NativeStationRows (Flavor)

variable {n m c r : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

structure Station (L : Layout q params c r) (slots : Fin q.addresses.size → Fin c) (v : Fin q.addresses.size) where
  donor : Flavor
  valid : donor.valid (cache q params) v
  event : Seen L (donor.handle v (slots v))
  price : donor.read event.record.2 v (slots v) = some (label q v)

def choice {L : Layout q params c r} {slots : Fin q.addresses.size → Fin c} (e : Boundary q params)
    (st : Station L slots e.pred.tail) : Choice e :=
  ⟨st.donor.source e.pred.tail,st.donor.eligible (cache q params) params.guard _ st.valid⟩

def writer {L : Layout q params c r} {slots : Fin q.addresses.size → Fin c} (e : Boundary q params)
    (st : Station L slots e.pred.tail) (live : L.placement.live (st.donor.handle e.pred.tail (slots e.pred.tail)) = true) :
    NativeCopiedBoundary.Writer L (fun a => slots a.site) e (choice e st) := by
  cases st with
  | mk f ok x priced =>
    cases f with
    | hard => exact ⟨⟨e.pred.tail,.hard⟩,x,live,.inl ⟨rfl,priced⟩⟩
    | directH => exact ⟨⟨e.pred.tail,.late⟩,x,live,.inl ⟨rfl,priced⟩⟩
    | terminalH => exact ⟨⟨e.pred.tail,.late⟩,x,live,.inr ⟨rfl,priced⟩⟩

theorem checked (compare : DecidableLE ℝ) (L : Layout q params c r) (slots : Fin q.addresses.size → Fin c)
    (reached : ∀ v, Nonempty (Station L slots v))
    (live : ∀ v (f : Flavor), f.valid (cache q params) v → L.placement.live (f.handle v (slots v)) = true)
    (registered : ∀ (e : Boundary q params) (w : Choice e), NativeCopiedBoundary.row (fun a => slots a.site) e w ∈
      NativeCopiedRows.register (NativeRoles.operations (edges q) (cache q params) params.guard) L.placement L.permits) :
    OutputChecker.check (NativeCopiedSolve.finish compare L) s = true := by
  classical
  let st := fun v => (reached v).some
  exact NativeCopiedBoundary.checked compare L (fun a => slots a.site) (fun e => choice e (st e.pred.tail))
    (fun e => registered e _) (fun e => ⟨writer e (st e.pred.tail) (live _ _ (st e.pred.tail).valid)⟩)

end UndirectedSSSP.NativeStationOutput
