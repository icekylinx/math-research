import ReferenceRadialNamed

/-! Materialize the native and full-reference detour vectors from one
physical dictionary run and one scaled-name cache. Checked consumers can
use this shared computation without changing their cutoff semantics. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialCache

open scoped NNReal
open ReferenceDetours (Batch)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

structure Values (out : Result) where
  original : Vector ℝ≥0 m
  reference : Vector ℝ≥0 out.reference.rows.length

private def value {size : Nat} (prices : Vector ℝ≥0 size) (row : Option (Fin size)) : ℝ≥0 :=
  (row.map prices.get).getD 0

/-- Both original and full row lookups reuse the same named jobs. The
multiplier runs at occupied dictionary addresses, not at original rows. -/
def compile (out : Result) (positive : ∀ i,0<(es i).cost) : Values out :=
  let batch := ReferenceOwners.compileDetours out positive
  let names := ReferenceDetourLedger.jobValues batch
  let originalKey := ReferenceDetourLedger.originalKey batch
  let fullKey := ReferenceDetourIndex.index batch
  ⟨originalKey.map (value names),fullKey.map (value names)⟩

theorem original_eq (out : Result) (positive : ∀ i,0<(es i).cost) :
    (compile out positive).original=ReferenceDetourLedger.detours (ReferenceOwners.compileDetours out positive) := by
  apply Vector.ext
  intro id h
  rw [compile,Vector.getElem_map,ReferenceDetourLedger.detours,Vector.getElem_ofFn]
  rfl

theorem reference_eq (out : Result) (positive : ∀ i,0<(es i).cost) :
    (compile out positive).reference=ReferenceDetourIndex.price out positive := by
  apply Vector.ext
  intro i h
  rw [compile,Vector.getElem_map,ReferenceDetourIndex.price,Vector.getElem_map]
  cases read : (ReferenceDetourIndex.index (ReferenceOwners.compileDetours out positive))[i] with
  | none => rfl
  | some slot => exact ReferenceDetourLedger.job_value (ReferenceOwners.compileDetours out positive) slot

/-- The joint compiler returns the literal original vector and the checked
auxiliary graph, driven by one scaled-name table. -/
def auxiliary (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) :=
  let prices := compile out positive
  (prices.original,ReferenceRadialAuxiliary.auxiliary out eta prices.reference)

private theorem auxiliary_congr (out : Result) (eta : ℝ≥0)
    {a b : Vector ℝ≥0 m} {d e : ReferenceRadialAuxiliary.Detours out}
    (native : a=b) (reference : d=e) :
    HEq (a,ReferenceRadialAuxiliary.auxiliary out eta d)
      (b,ReferenceRadialAuxiliary.auxiliary out eta e) := by
  subst b
  subst e
  rfl

theorem auxiliary_eq (out : Result) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) :
    HEq (auxiliary out eta positive)
      (ReferenceDetourLedger.detours (ReferenceOwners.compileDetours out positive),
        ReferenceRadialAuxiliary.compile out eta positive) := by
  exact auxiliary_congr out eta (original_eq out positive) (reference_eq out positive)

end UndirectedSSSP.ReferenceRadialCache
