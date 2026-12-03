import NativeGroupedSolve

/-! A unit postorder block marks every positive-quotient vertex and gives
an input-independent all-hard setting for the copied executor. -/

noncomputable section

namespace UndirectedSSSP.NativeUnitBlock

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)

variable {n m k : Nat} {s : Fin n}

theorem selected {es : OriginalMarks.Original n m} (p : OriginalMarks.Prepared es s k)
    (unit : k = 1) (v : Fin n) : OriginalMarks.selected p v = true := by
  subst k
  let bits := OriginalMarks.selected p
  let perm := MarkedMST.permutation es bits p.tree
  let x := perm.symm v
  have atV : MarkedMST.location es bits p.tree.tree x = v := perm.apply_symm_apply v
  have mark : MarkTree.mark x := by
    by_contra clear
    have tooSmall := AutomaticMarkedMST.surviving_size es p.tree 1 bits
      (fun a ha => (p.pick.agreement a).mpr (.inr ha)) x clear
    have self : x ∈ NearestMarks.deleted x := by
      classical
      apply Finset.mem_filter.mpr
      exact ⟨List.mem_toFinset.mpr (NearestMarks.sites_complete x),clear,.refl⟩
    have positive := Finset.card_pos.mpr ⟨x,self⟩
    omega
  exact atV ▸ (MarkedMST.marking es bits p.tree.tree x).mp mark

variable {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}

theorem hard (q : mask.Quotient) (params : Parameters) (unit : params.block = 1) (v : Fin q.addresses.size) :
    ((NativeRoles.table (geometry q params)).get v).hard = true := by
  let p := NativeGroupedSolve.prepared q params
  let stage := HardeningPipeline.run p (NativeGroupedSolve.positive q) params.blockPositive
    params.half params.halfPositive params.candidate params.comparable params.guard
  rw [NativeRoles.table_read]
  change stage.hard.get v = true
  have flags := (HardeningPipeline.run_exact p (NativeGroupedSolve.positive q) params.blockPositive
    params.half params.halfPositive params.candidate params.comparable params.guard 0).1 v
  exact flags.mpr ⟨NativeGrouping.number stage.old.label v,.refl,.inl ⟨v,rfl,selected p unit v⟩⟩

theorem unowned (q : mask.Quotient) (params : Parameters) (unit : params.block = 1) (v : Fin q.addresses.size) :
    (geometry q params).owner.get v = none := by
  apply (NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q params) (NativeGroupedSolve.positive q)
    params.blockPositive params.half params.halfPositive params.candidate params.comparable params.guard
    params.envelopeDenominator params.floor v).mpr
  have marked := hard q params unit v
  rwa [NativeRoles.table_read] at marked

end UndirectedSSSP.NativeUnitBlock
