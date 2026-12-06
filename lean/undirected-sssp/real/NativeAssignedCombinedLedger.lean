import NativeAssignedAtomPurchases

/-! The same compiled forest pays exterior and atom purchases by their
actual source slots. The residual contains only endpoints with no such quotation. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
namespace UndirectedSSSP.NativeAssignedCombinedLedger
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

local notation "atoms" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "unit" => NativeAssignedAtomStock.arity atoms eps
local notation "mass" => NativeAssignedAtomStock.allowance atoms eps
local notation "money" => NativeAssignedAtomStock.price atoms eps
local notation "log" => NativeAssignedAtomPurchases.hits out eps C cp δ η
local notation "remaining" => NativeAssignedAtomPurchases.remainder out eps C cp δ η
local notation "ext" => NativeAssignedOuterForest.hits out eps C cp δ η
local notation "outer" => ∑g : Member rows,NativeAssignedWeightedSlots.peak (arity q limit) (ledger ext) g*budget q limit g

def atomHits := (pool).flatMap log
def residual := ((pool).map remaining).sum
def atomBudget := ∑j : NativeAssignedAtomStock.Index atoms eps,
  NativeAssignedWeightedSlots.peak unit (atomHits out eps C cp δ η) j*mass j

theorem atom_funds : NativeAssignedOuterForest.remainder out eps C cp δ η≤atomBudget out eps C cp δ η+residual out eps C cp δ η := by
  let due := fun p : NativeAssignedAtomStock.Slot atoms eps × ℝ => p.2*money p.1
  have all (xs : List (Fin f.roots.size)) : (xs.map owed).sum≤(((xs.flatMap log).map due).sum)+(xs.map remaining).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have first := NativeAssignedAtomPurchases.local_cost out eps C cp δ η x
      change owed x≤((log x).map due).sum+remaining x at first
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
      linarith only [first,ih]
  exact (all pool).trans (add_le_add (NativeAssignedAtomStock.aggregate atoms eps (atomHits out eps C cp δ η)) le_rfl)

theorem total :
    ((pool).map (NativeAssignedOuterForest.credit out eps C cp δ η)).sum≤
      70*(((pool).map (fun i => OrderedCuts.rank.lpack ((Y).trees i.val))).sum:ℝ)+
        48*(outer+atomBudget out eps C cp δ η+residual out eps C cp δ η) := by
  have forestBound := NativeAssignedOuterForest.total out eps C cp δ η
  have atom := atom_funds out eps C cp δ η
  have combined : outer+NativeAssignedOuterForest.remainder out eps C cp δ η≤
      outer+atomBudget out eps C cp δ η+residual out eps C cp δ η := by linarith only [atom]
  exact forestBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left combined (by norm_num : (0:ℝ)≤48)))

variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)
local notation "allRows" => NativeShadowMerge.records q0 limit0

theorem input : ((List.finRange (F).roots.size).map (NativeAssignedOuterForest.credit built eps0 C cp δ η)).sum≤
    70*((95872*q0.addresses.size:Nat):ℝ)+
      48*((∑g : Member allRows,NativeAssignedWeightedSlots.peak (arity q0 limit0)
        (ledger (NativeAssignedOuterForest.hits built eps0 C cp δ η)) g*budget q0 limit0 g)+
        atomBudget built eps0 C cp δ η+residual built eps0 C cp δ η) := by
  have all := total built eps0 C cp δ η
  have pop := NativeAssignedTreeVolume.actual q0 η limit0 ε0 eps0 C cp δ
  exact all.trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pop) (by norm_num : (0:ℝ)≤70)) le_rfl)

end UndirectedSSSP.NativeAssignedCombinedLedger
