import NativeAssignedFallbackSource
import NativeAssignedSourceUnits
import NativeAssignedSourceLoad
import NativeGraftNormalizedSource

/-! The same compiled forest pays exterior and atom purchases by their
actual source slots. The residual contains only endpoints with no such quotation. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
namespace UndirectedSSSP.NativeAssignedSourceLedger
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

local notation "state" => NativeGraftCombinedRoster.state atoms
local notation "I" => Fin (NativeGraftCombinedNames.Count q)
local notation "shape" => NativeGraftInnerSources.Shape q
local notation "fund" => NativeGraftNormalizedSource.bill C cp
local notation "rate" => NativeAssignedSourceUnits.unit C cp

include eps in
theorem terms (r : I) (t : shape) (stored : (state).trees.get r=some t) :
    0≤rate t ∧ NativePreplacementClocks.weight t≤rate t*fund t ∧ 0≤fund t := by
  have free (e) (inside : e∈t.links) (zero : e.height≤0) : (e.id:ℝ)=0 := by
    obtain ⟨nonneg,cost⟩ := NativeGraftCombinedMetric.priced atoms eps stored inside
    rw [le_antisymm zero nonneg,mul_zero] at cost
    exact le_antisymm cost e.id.coe_nonneg
  have order := NativeGraftSourceHierarchy.actual atoms eps stored
  have pair := NativeAssignedSourceUnits.normalized C cp t order free
  exact ⟨pair.1,pair.2,NativeAssignedSourceUnits.funds_nonneg C cp t order free⟩

variable (i : Fin f.roots.size)
local notation "actual" => NativeAssignedFallbackSource.component out eps C cp δ η i

def address : I := Classical.choose actual
def source : shape := Classical.choose (Classical.choose_spec actual)
local notation "r" => address out eps C cp δ η i
local notation "t" => source out eps C cp δ η i

theorem certificate : (state).trees.get r=some t ∧ ∀e∈NativeAssignedOuterPurchases.word out eps C cp δ η i,
    ((paid e.2.1 e.2.2).amount:ℝ)≤2*NativePreplacementClocks.weight t :=
  Classical.choose_spec (Classical.choose_spec actual)

def tariff {p0 : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
    {cap0 : NativeAtomCapIndex.Compiled q limit} (b0 : NativeAtomBank.Bank q limit p0 cap0 ε)
    (C0 : Nat) (pos0 : 0<C0) (j : Fin (NativeGraftCombinedNames.Count q)) : ℝ :=
  ((((NativeGraftCombinedRoster.state b0).trees.get j).map (NativeGraftNormalizedSource.bill C0 pos0))).getD 0

def unpaid := (NativeAssignedAtomPurchases.pending out eps C cp δ η i).filter
  (fun e => (NativeAssignedAtomPurchases.selected out eps C cp e.2.1 e.2.2).isNone)
def visits : List (I × ℝ) := (unpaid out eps C cp δ η i).map (fun e => (r,rate t/e.1))

theorem per_root : remaining i≤2*((visits out eps C cp δ η i).map (fun p => p.2*tariff atoms C cp p.1)).sum := by
  have root := certificate out eps C cp δ η i
  have scale := terms (ε:=ε) eps C cp r t root.1
  have price : tariff atoms C cp r=fund t := by simp only [tariff,root.1,Option.map_some,Option.getD_some]
  let xs := unpaid out eps C cp δ η i
  have one (e) (member : e∈xs) : ((paid e.2.1 e.2.2).amount:ℝ)/e.1≤2*((rate t/e.1)*tariff atoms C cp r) := by
    have original := (List.mem_filter.mp (List.mem_filter.mp member).1).1
    have lower := (root.2 e original).trans (mul_le_mul_of_nonneg_left scale.2.1 (by norm_num : (0:ℝ)≤2))
    have pos := NativeAssignedOuterPurchases.width out eps C cp δ η i e original
    rw [price]
    apply (div_le_div_of_nonneg_right lower pos.le).trans_eq
    ring
  have all (ys : List _) (valid : ∀e∈ys,e∈xs) :
      (ys.map (fun e => ((paid e.2.1 e.2.2).amount:ℝ)/e.1)).sum≤
        2*(ys.map (fun e => rate t/e.1*tariff atoms C cp r)).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      have a := one x (valid x List.mem_cons_self)
      have b := ih (fun u h => valid _ (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,mul_add]
      exact add_le_add a b
  simpa only [NativeAssignedAtomPurchases.remainder,visits,List.map_map,Function.comp_def,xs,unpaid] using all xs (fun _ h => h)

def trace := (pool).flatMap (visits out eps C cp δ η)
def congestion := NativeAssignedSourceLoad.maximum (trace out eps C cp δ η)

theorem total_paid : (∑ j : I,tariff atoms C cp j)=NativeGraftNormalizedSource.total atoms C cp := by
  rw [←List.toFinset_finRange (NativeGraftCombinedNames.Count q),List.sum_toFinset _ (List.nodup_finRange _)]
  let f := (state).trees.get
  have all (xs : List I) : (xs.map (fun j => ((f j).map fund).getD 0)).sum=((xs.filterMap f).map fund).sum := by
    induction xs with
    | nil => rfl
    | cons j xs ih => cases h : f j <;> simp [h,ih]
  exact all _

theorem residual_bound : NativeAssignedCombinedLedger.residual out eps C cp δ η≤2*congestion out eps C cp δ η*
    ((3+4*(C:ℝ)*(1+335/(ε:ℝ)))*(129*q.addresses.size:Nat)) := by
  let price := fun p : I × ℝ => p.2*tariff atoms C cp p.1
  have all (xs : List (Fin f.roots.size)) : (xs.map remaining).sum≤
      2*(((xs.flatMap (visits out eps C cp δ η)).map price).sum) := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      have one := per_root out eps C cp δ η u
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,mul_add]
      exact add_le_add one ih
  have nonneg (j : I) : 0≤tariff atoms C cp j := by
    unfold tariff
    cases h : (state).trees.get j with
    | none => exact le_rfl
    | some a => exact (terms (ε:=ε) eps C cp j a h).2.2
  have highest := NativeAssignedSourceLoad.bounded (trace out eps C cp δ η) (tariff atoms C cp) nonneg
  rw [total_paid] at highest
  have catalog := NativeGraftNormalizedSource.aggregate atoms C cp eps
  have combine := highest.trans (mul_le_mul_of_nonneg_left catalog (NativeAssignedSourceLoad.positive _))
  exact (all pool).trans ((mul_le_mul_of_nonneg_left combine (by norm_num : (0:ℝ)≤2)).trans_eq (mul_assoc ..).symm)


variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)
local notation "allRows" => NativeShadowMerge.records q0 limit0

theorem input_bound : ((List.finRange (F).roots.size).map (NativeAssignedOuterForest.credit built eps0 C cp δ η)).sum≤
    70*((95872*q0.addresses.size:Nat):ℝ)+
      48*((∑g : Member allRows,NativeAssignedWeightedSlots.peak (arity q0 limit0)
        (ledger (NativeAssignedOuterForest.hits built eps0 C cp δ η)) g*budget q0 limit0 g)+
        NativeAssignedCombinedLedger.atomBudget built eps0 C cp δ η+
        2*congestion built eps0 C cp δ η*((3+4*(C:ℝ)*(1+335/(ε0:ℝ)))*(129*q0.addresses.size:Nat))) := by
  have programs := NativeAssignedCombinedLedger.input C cp δ η q0 limit0 ε0 eps0
  have sourceBound := residual_bound built eps0 C cp δ η
  exact programs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl sourceBound)
    (by norm_num : (0:ℝ)≤48)))

end UndirectedSSSP.NativeAssignedSourceLedger
