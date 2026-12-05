import NativeAssignedOuterPurchases
import NativeAssignedTreeVolume

/-! Aggregate all installed root programs before taking the maximum
weighted visit count of any single primitive at an exterior parent. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
namespace UndirectedSSSP.NativeAssignedOuterForest
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeAssignedOuterStock (arity budget fee debit)
open NativeAssignedOuterPurchases (assigned ledger residual)
open NativeAssignedPhysicalOffers (winner candidates inventory)
open NativeAdjacentBoundaries (edges)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0}
  {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)} {d : Directory _ f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "rows" => NativeShadowMerge.records q limit
local notation "idx" => NativeRosterDirectory.build rows
local notation "receipt" => NativePhysicalOuterOffers.Receipt q limit idx
local notation "cell" => NativeAssignedWeightedSlots.Slot (arity q limit)
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "H" => Handle q fresh

local instance : DecidableEq (Member (NativeShadowMerge.records q limit)) := Classical.decEq _
local instance : Fintype (Member (NativeShadowMerge.records q limit)) :=
  Fintype.ofList (NativeCatalogBoundaries.catalog rows).entries.attach (fun _ => List.mem_attach ..)

variable (δ : ℝ≥0) (η : ℝ)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q fresh))
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "store" => inventory out eps C cp δ η
local notation "paid" => adjacent base (buckets store)

local notation "pool" => List.finRange f.roots.size
local notation "stock" => assigned out eps C cp δ η
local notation "owed" => residual out eps C cp δ η
local notation "code" => NativeAssignedPhysicalOffers.compile out eps C cp δ η

def credit (i : Fin f.roots.size) := NativeCappedRecursiveCredit.budget (code i).depth (code i).program
def hits := (pool).flatMap stock
def remainder := ((pool).map owed).sum

theorem total : ((pool).map (credit out eps C cp δ η)).sum≤
    70*(((pool).map (fun i => OrderedCuts.rank.lpack ((Y).trees i.val))).sum:ℝ)+
      48*((∑g : Member rows,NativeAssignedWeightedSlots.peak (arity q limit)
        (ledger (hits out eps C cp δ η)) g*budget q limit g)+remainder out eps C cp δ η) := by
  let feeOf := fun p : receipt × ℝ => p.2*(p.1.fee idx:ℝ)
  let population := fun i : Fin f.roots.size => OrderedCuts.rank.lpack ((Y).trees i.val)
  have all (xs : List (Fin f.roots.size)) :
      (xs.map (credit out eps C cp δ η)).sum≤70*((xs.map population).sum:ℝ)+
        48*((((xs.flatMap stock).map feeOf).sum)+(xs.map owed).sum) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have first := NativeAssignedOuterPurchases.rawProgram out eps C cp δ η x
      change credit out eps C cp δ η x≤70*(population x:ℝ)+48*(((stock x).map feeOf).sum+owed x) at first
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,List.flatMap_cons,List.map_append,List.sum_append]
      linarith only [first,ih]
  have est := all pool
  have funds := NativeAssignedOuterPurchases.charged (q:=q) (limit:=limit) (hits out eps C cp δ η)
  exact est.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add funds le_rfl) (by norm_num : (0:ℝ)≤48)))

variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)
local notation "allRows" => NativeShadowMerge.records q0 limit0

theorem input :
    ((List.finRange (F).roots.size).map (credit built eps0 C cp δ η)).sum≤
      70*((95872*q0.addresses.size:Nat):ℝ)+
      48*((∑g : Member allRows,NativeAssignedWeightedSlots.peak (arity q0 limit0)
        (ledger (hits built eps0 C cp δ η)) g*budget q0 limit0 g)+remainder built eps0 C cp δ η) := by
  have est := total built eps0 C cp δ η
  have pop := NativeAssignedTreeVolume.actual q0 η limit0 ε0 eps0 C cp δ
  exact est.trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pop) (by norm_num : (0:ℝ)≤70)) le_rfl)

end UndirectedSSSP.NativeAssignedOuterForest
