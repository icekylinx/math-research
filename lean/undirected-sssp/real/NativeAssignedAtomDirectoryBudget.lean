import NativeAssignedDyadicMass

/-! Intrinsic mass is billed at each entry of the actual atom directory.
The accumulator proof follows the two recursive scans and keeps all
repeated saved rows. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAtomDirectoryBudget
open scoped NNReal
open NativeMergeHierarchy (Tree)
open NativeRecordLegs (Outer)
open NativeGraftPositiveScale (Input Edge view)
open NativeAssignedDyadicMass (bill Spaced)
open NativeScaleDivergence (Aligned)
open NativeShadowSeeds (seed back)
open ExecutableFrontend (InputEdges SourceMask)
open NativeCertificateOrder (start)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit p idx ε)
local notation "K" => NativeGraftCombinedNames.Count q
local notation "entry" => NativeAtomBank.Entry q limit p idx ε
local notation "clock" => Tree K (Edge K) ℝ
local notation "row" => entry×clock
local notation "shape" => NativeGraftInnerSources.shape
local notation "source" => NativeGraftCombinedForest.tree b
local notation "state" => NativeGraftCombinedRoster.state b
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)

def charge (z : row) := bill (shape z.1) z.2 none

def total (C : Nat) (cp : 0<C) := ((NativeInnerScaleSlots.pool b C cp).map charge).sum

private theorem saved (rate : ℝ) (positive : 0≤rate) (t : Outer q) (T : clock) (tail : List row)
    (real : (NativeGraftCombinedPockets.build b t).Ordered)
    (prices : ∀e∈(NativeGraftCombinedPockets.build b t).links,(e.id:ℝ)≤rate*e.height)
    (aligned : Aligned (view (NativeGraftCombinedPockets.build b t)) T) (space : Spaced none T) :
    ((NativeInnerScaleSlots.save b t T tail).map charge).sum≤
      4*rate*((NativeGraftCombinedPockets.build b t).links.length:ℝ)+(tail.map charge).sum := by
  cases hit : NativeGraftCutLookup.lookup b (start t).val with
  | none =>
    simp only [NativeInnerScaleSlots.save,hit]
    exact le_add_of_nonneg_left (by positivity)
  | some e =>
    simp only [NativeGraftCombinedPockets.build,hit] at real prices aligned ⊢
    have cap := NativeAssignedDyadicMass.root rate positive (shape e) real prices T aligned space
    simpa only [NativeInnerScaleSlots.save,hit,List.map_cons,List.sum_cons,charge] using
      add_le_add cap (le_refl (tail.map charge).sum)

private theorem scanned (rate : ℝ) (positive : 0≤rate) (t : Outer q) (T : clock) (tail : List row)
    (real : (source t).Ordered) (prices : ∀e∈(source t).links,(e.id:ℝ)≤rate*e.height)
    (aligned : Aligned (view (source t)) T) (space : Spaced none T) :
    ((NativeInnerScaleSlots.scan b t T tail).map charge).sum≤
      4*rate*((source t).links.length:ℝ)+(tail.map charge).sum := by
  induction t generalizing T tail with
  | leaf x => exact saved b rate positive _ T tail real prices aligned space
  | join l e r il ir =>
    by_cases zero : e.height=0
    · simp only [NativeGraftCombinedForest.tree,if_pos zero] at real prices aligned ⊢
      rw [NativeInnerScaleSlots.scan,if_pos zero]
      exact saved b rate positive _ T tail real prices aligned space
    · let edge := NativeGraftCombinedForest.outer (index:=idx) (ε:=ε) e
      have actual : source (.join l e r)=.join (source l) edge (source r) := by
        simp only [NativeGraftCombinedForest.tree,if_neg zero,edge]
      rw [actual] at real prices aligned ⊢
      cases T with
      | leaf x =>
        rw [NativeInnerScaleSlots.scan,if_neg zero]
        exact le_add_of_nonneg_left (by positivity)
      | join L u R =>
        by_cases hp : 0<edge.height
        swap
        · rw [view,dif_neg hp] at aligned
          cases aligned
        rw [view,dif_pos hp] at aligned
        cases aligned with
        | join _ _ _ _ left right =>
          have before := ir R tail real.2.1
            (fun z hz=>prices z (List.mem_cons_of_mem _ (List.mem_append_right _ hz))) right
            (NativeAssignedDyadicMass.reset _ _ space.2.2)
          have after := il L (NativeInnerScaleSlots.scan b r R tail) real.1
            (fun z hz=>prices z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))) left
            (NativeAssignedDyadicMass.reset _ _ space.2.1)
          rw [NativeInnerScaleSlots.scan,if_neg zero]
          change ((NativeInnerScaleSlots.scan b l L (NativeInnerScaleSlots.scan b r R tail)).map charge).sum≤_
          simp only [Tree.links,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one,mul_add]
          linarith only [after,before,positive]

theorem input (C : Nat) (cp : 0<C) (eps : 0<ε) :
    (ε:ℝ)*total b C cp≤172860*(q.addresses.size:ℝ) := by
  let rate := 335/(ε:ℝ)
  have small : 0<(ε:ℝ) := by exact_mod_cast eps
  have nonnegative : 0≤rate := by dsimp [rate];positivity
  let compile := NativeBufferedScaleSlots.sourceClock b C cp
  let amount := fun t : Outer q=>((NativeInnerScaleSlots.scan b t (compile t) []).map charge).sum
  have one (t : Outer q) (ht : t∈roots) : amount t≤4*rate*((source t).links.length:ℝ) := by
    have listed : source t∈NativeGraftCombinedRoster.complete (NativeGraftCombinedForest.forest b) :=
      List.mem_append_left _ (List.mem_map_of_mem ht)
    have read := (NativeGraftCombinedRoster.stored b eps _ _).mpr ⟨listed,rfl⟩
    have real := NativeGraftSourceHierarchy.actual b eps read
    have aligned := NativeScaleDivergence.raw C cp _ (NativeGraftPositiveScale.ordered _ real)
    have spacing := NativeAssignedDyadicMass.safe C none _ (NativeGraftNormalizedSource.safe b C cp eps read)
    simpa only [amount,List.map_nil,List.sum_nil,add_zero] using scanned b rate nonnegative t
      (compile t) [] real (fun e he=>(NativeGraftCombinedMetric.priced b eps read he).2) aligned spacing
  have sum (ts : List (Outer q)) (listed : ts⊆roots) :
      (((ts.flatMap (fun t=>NativeInnerScaleSlots.scan b t (compile t) [])).map charge).sum)≤
        4*rate*(((ts.map source).flatMap Tree.links).length:ℝ) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have first := one t (listed List.mem_cons_self)
      have rest := ih (fun x hx=>listed (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons,List.map_cons,List.map_append,List.sum_append,List.length_append,Nat.cast_add,mul_add]
      exact add_le_add first rest
  have available := (NativeGraftCombinedRoster.partition b eps).length_eq
  rw [NativeGraftCombinedRoster.flat,List.length_append,List.length_finRange] at available
  have universe_ : K≤129*q.addresses.size := by
    have bound := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
    unfold NativeGraftCombinedNames.Count NativeGraftSourceProgram.oldCount
    omega
  have size : ((((roots).map source).flatMap Tree.links).length:ℝ)≤129*(q.addresses.size:ℝ) := by
    have v := NativeSubatomScaleSource.volume ((roots).map source)
    change (((roots).map source).flatMap Tree.leaves).length+_=K at available
    exact_mod_cast (show (((roots).map source).flatMap Tree.links).length≤129*q.addresses.size by omega)
  have bound := (sum roots (fun _ h=>h)).trans (mul_le_mul_of_nonneg_left size (by positivity))
  have cooled := mul_le_mul_of_nonneg_left bound small.le
  change (ε:ℝ)*total b C cp≤(ε:ℝ)*(4*rate*(129*(q.addresses.size:ℝ))) at cooled
  apply cooled.trans_eq
  dsimp [rate]
  field_simp [small.ne'] <;> ring

end UndirectedSSSP.NativeAssignedAtomDirectoryBudget
