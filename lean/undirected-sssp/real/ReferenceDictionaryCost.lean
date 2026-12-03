import ReferenceRadialCache
import GlobalCost

/-! Actual §7 dictionary sizes and coarse work absorb the full original
row population, even when many parallel original IDs share a host pair. -/

noncomputable section

namespace UndirectedSSSP.ReferenceDictionaryCost

open scoped NNReal BigOperators
open ReferenceDetours (Batch)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

theorem pivots_le_original (out : Result) : out.selection.pivots.length≤n := by
  have unique : out.selection.pivots.Nodup := by
    rw [out.selection_exact]
    exact ReferencePivots.nodes_nodup _ _
  rw [←List.toFinset_card_of_nodup unique]
  simpa using Finset.card_le_univ out.selection.pivots.toFinset

theorem job_count (out : Result) (positive : ∀ i,0<(es i).cost) :
    (ReferenceOwners.compileDetours out positive).count≤out.reference.rows.length :=
  ReferenceDetours.request_count out (ReferenceOwners.arms out)

theorem full_rows_bound (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included) :
    out.reference.rows.length≤64*m+n := by
  rw [literal]
  exact HostReference.compile_size g factor included

/-- This comparison uses the actual post-cut job ledger. Repeated roles
at one original edge do not change its fixed volume ceiling. -/
theorem jobs_le_original (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost) :
    (ReferenceOwners.compileDetours out positive).count≤64*m+n :=
  (job_count out positive).trans (full_rows_bound out factor literal)

abbrev scanFactor : Nat :=
  7840*(3^3*((17+1)*(2*3^3)+17)+(1+4*6^6)+1)

theorem measured_failed_scans (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost) :
    let batch := ReferenceOwners.compileDetours out positive
    (∑ i : Fin batch.count, FailureDensity.scanFee batch.keys i)≤64*scanFactor*(m+n+2) := by
  intro batch
  have measured := GlobalCost.coarse_localization batch.keys (multiplicity := 17)
    (pivots_le_original out) (out.pivot_bound)
  have rows := jobs_le_original out factor literal positive
  have linear : batch.count+n+2≤64*(m+n+2) := by change batch.count≤64*m+n at rows; omega
  exact measured.trans ((Nat.mul_le_mul_left scanFactor linear).trans_eq (by ac_rfl))

abbrev coefficient (power : Nat) : Nat :=
  3^power*((17+1)*(2*power^power)+17)+(1+4*(power*2)^(power*2))

/-- The exact coarse polynomial charge is absorbed by the original
vertices and incidences. This also handles highly parallel inputs. -/
theorem coarse_polynomial (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost)
    (power : Nat) (nonzero : 0<power) (allowed : power≤64) :
    let batch := ReferenceOwners.compileDetours out positive
    (out.selection.pivots.length+1)*(CoarseDictionary.width out.selection.pivots.length batch.count)^power ≤
      64*coefficient power*(m+n+2) := by
  intro batch
  have measured := GlobalCost.coarse_power_work n batch.count out.selection.pivots.length 17 power
    (pivots_le_original out) nonzero allowed out.pivot_bound
  have rows := jobs_le_original out factor literal positive
  have linear : batch.count+n+2≤64*(m+n+2) := by change batch.count≤64*m+n at rows; omega
  exact measured.trans ((Nat.mul_le_mul_left (coefficient power) linear).trans_eq (by ac_rfl))

/-- The polynomial part of the coarse naming work from the paper. -/
theorem coarse_naming_polynomial (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost) :
    let batch := ReferenceOwners.compileDetours out positive
    (out.selection.pivots.length+1)*(CoarseDictionary.width out.selection.pivots.length batch.count)^23 ≤
      64*coefficient 23*(m+n+2) :=
  coarse_polynomial out factor literal positive 23 (by decide) (by decide)

private theorem starts_count (ratio : ℝ≥0) (old : Option ℝ≥0) (xs : List ℝ≥0) :
    (PermanentBands.starts ratio old xs).length≤xs.length := by
  induction xs generalizing old with
  | nil => simp [PermanentBands.starts]
  | cons x xs ih =>
    cases old with
    | none =>
      exact Nat.succ_le_succ (ih (some x))
    | some a =>
      simp only [PermanentBands.starts]
      split
      · exact (ih (some a)).trans (Nat.le_succ _)
      · exact Nat.succ_le_succ (ih (some x))

private theorem bands_count {P E : Nat} (keys : DictionaryRun.Input P E) :
    DictionaryRun.count keys≤P := by
  have take := starts_count (PermanentBands.ratio P) none (PermanentBands.weights keys.edges)
  have source : (PermanentBands.weights keys.edges).length=(PermanentBands.handles keys.edges).length := by
    simp [PermanentBands.weights]
  exact take.trans (source ▸ BandSites.tree_size keys.edges)

/-- Occupied slots of the actual scaled name cache. Each occupied entry
performs exactly its single multiplication on the cached representative. -/
def occupied (out : Result) (positive : ∀ i,0<(es i).cost) : Nat :=
  let batch := ReferenceOwners.compileDetours out positive
  let prices := ReferenceDetourLedger.scaled batch (ReferenceDetourLedger.addresses batch)
  (prices.toList.filter Option.isSome).length

theorem occupied_bound (out : Result) (positive : ∀ i,0<(es i).cost) :
    let p := out.selection.pivots.length
    let batch := ReferenceOwners.compileDetours out positive
    occupied out positive≤p*(7*CoarseDictionary.width p batch.count) := by
  intro p batch
  let prices := ReferenceDetourLedger.scaled batch (ReferenceDetourLedger.addresses batch)
  have entries : occupied out positive≤DictionaryRun.count batch.keys*(DictionaryRun.top batch.keys+1) := by
    exact (List.length_filter_le Option.isSome prices.toList).trans_eq Vector.length_toList
  exact entries.trans (Nat.mul_le_mul (bands_count batch.keys) (DictionaryStretch.top_le batch.keys))

theorem occupied_linear (out : Result) (factor : ℝ≥0)
    (literal : out.reference=HostReference.compile g factor included) (positive : ∀ i,0<(es i).cost) :
    occupied out positive≤7*(64*coefficient 1)*(m+n+2) := by
  let p := out.selection.pivots.length
  let batch := ReferenceOwners.compileDetours out positive
  let width := CoarseDictionary.width p batch.count
  have power := coarse_polynomial out factor literal positive 1 (by decide) (by decide)
  change (p+1)*width^1≤_ at power
  rw [pow_one] at power
  calc
    _ ≤ p*(7*width) := occupied_bound out positive
    _ = 7*(p*width) := by ac_rfl
    _ ≤ 7*((p+1)*width) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    _ ≤ _ := (Nat.mul_le_mul_left _ power).trans_eq (by ac_rfl)

end UndirectedSSSP.ReferenceDictionaryCost
