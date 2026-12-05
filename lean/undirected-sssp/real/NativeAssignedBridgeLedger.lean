import NativeAssignedIndexedForest
import NativeAssignedSourceLedger
import NativeAssignedBridgeEdges

/-! Purchase the actual connecting bridges, separately from the already
normalized terminal packets. Each bridge is charged to its first exterior,
atom, or original-component certificate, at its own installed unit. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
namespace UndirectedSSSP.NativeAssignedBridgeLedger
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
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "rows" => NativeShadowMerge.records q limit
local notation "idx" => NativeRosterDirectory.build rows
local notation "receipt" => NativePhysicalOuterOffers.Receipt q limit idx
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

local notation "atoms" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "unit" => NativeAssignedAtomStock.arity atoms eps
local notation "mass" => NativeAssignedAtomStock.allowance atoms eps
local notation "money" => NativeAssignedAtomStock.price atoms eps

local notation "I" => Fin (NativeGraftCombinedNames.Count q)
local notation "fund" => NativeGraftNormalizedSource.bill C cp
local notation "rate" => NativeAssignedSourceUnits.unit C cp

local notation "frame" => NativeAssignedPromotedJobs.frames q P fresh δ seed good δ.coe_nonneg large η micro
local notation "outerRead" => NativeAssignedOuterPurchases.read out eps C cp
local notation "innerRead" => NativeAssignedAtomPurchases.selected out eps C cp
local notation "oldRoot" => NativeAssignedSourceLedger.address out eps C cp δ η
local notation "oldTree" => NativeAssignedSourceLedger.source out eps C cp δ η
local notation "fare" => fun a b => (paid a b).amount
local notation "cash" => NativeAssignedSourceLedger.tariff atoms C cp
local notation "slot" => NativeAssignedAtomStock.Slot atoms eps
local notation "Word" => ℝ×H×H
abbrev Bill (A B J : Type) := (A × ℝ) ⊕ ((B × ℝ) ⊕ (J × ℝ))
local notation "moneyRow" => Bill receipt slot I

def bridges (i : Fin f.roots.size) := NativeAssignedBridgeEdges.list (frame i.val) (label i)

def receiptAt (i : Fin f.roots.size) (e : Word) : moneyRow :=
  match outerRead e.2.1 e.2.2 with
  | some r => .inl (r,e.1⁻¹)
  | none => match innerRead e.2.1 e.2.2 with
    | some s => .inr (.inl (s,e.1⁻¹))
    | none => .inr (.inr (oldRoot i,rate (oldTree i)/e.1))

def physical (i : Fin f.roots.size) := ((bridges out eps C cp δ η i).map (receiptAt out eps C cp δ η i))

def value : moneyRow → ℝ
  | .inl (r,w) => w*(r.fee idx:ℝ)
  | .inr (.inl (s,w)) => w*money s
  | .inr (.inr (j,w)) => 2*(w*cash j)

theorem purchase (i : Fin f.roots.size) (e : Word) (real : e∈bridges out eps C cp δ η i) :
    ((paid e.2.1 e.2.2).amount:ℝ)/e.1≤value (q:=q) (limit:=limit) (ε:=ε) eps C cp (receiptAt out eps C cp δ η i e) := by
  have hit : e∈NativeAssignedOuterPurchases.word out eps C cp δ η i :=
    (NativeAssignedBridgeEdges.occurs (frame i.val) (label i)).subset real
  cases ext : outerRead e.2.1 e.2.2 with
  | some r =>
    simpa only [receiptAt,ext,value] using NativeAssignedOuterPurchases.compareOne out eps C cp δ η i e hit r ext
  | none =>
    cases atom : innerRead e.2.1 e.2.2 with
    | some s =>
      simpa only [receiptAt,ext,atom,value] using NativeAssignedAtomPurchases.compareOne out eps C cp δ η i e hit s atom
    | none =>
      obtain ⟨stored,covers⟩ := NativeAssignedSourceLedger.certificate out eps C cp δ η i
      have facts := NativeAssignedSourceLedger.terms (ε:=ε) eps C cp _ _ stored
      have fee : cash (oldRoot i)=fund (oldTree i) := by simp only [NativeAssignedSourceLedger.tariff,stored,Option.map_some,Option.getD_some]
      have bound := (covers e hit).trans (mul_le_mul_of_nonneg_left facts.2.1 (by norm_num : (0:ℝ)≤2))
      have pos := NativeAssignedOuterPurchases.width out eps C cp δ η i e hit
      simp only [receiptAt,ext,atom,value,fee]
      exact (div_le_div_of_nonneg_right bound pos.le).trans_eq (by ring)

local notation "rateOf" => value (q:=q) (limit:=limit) (ε:=ε) eps C cp

theorem purchased (i : Fin f.roots.size) : NativeAssignedOwnedForest.roads out eps C cp δ η i≤
    ((physical out eps C cp δ η i).map rateOf).sum := by
  rw [show NativeAssignedOwnedForest.roads out eps C cp δ η i=_ from
    (NativeAssignedBridgeEdges.charged fare (frame i.val) (label i)).symm]
  simp only [physical,List.map_map,Function.comp_def]
  exact List.sum_le_sum (purchase out eps C cp δ η i)

def allRows := (pool).flatMap (physical out eps C cp δ η)
local notation "bought" => allRows out eps C cp δ η

theorem total : ((pool).map (NativeAssignedOwnedForest.roads out eps C cp δ η)).sum≤((bought).map rateOf).sum := by
  have bound (xs : List (Fin f.roots.size)) : (xs.map (NativeAssignedOwnedForest.roads out eps C cp δ η)).sum≤
      ((xs.flatMap (physical out eps C cp δ η)).map rateOf).sum := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
      exact add_le_add (purchased out eps C cp δ η j) ih
  exact bound pool

def exterior {A B J : Type} (xs : List (Bill A B J)) : List (A × ℝ) :=
  xs.filterMap fun | .inl p => some p | _ => none

def interior {A B J : Type} (xs : List (Bill A B J)) : List (B × ℝ) :=
  xs.filterMap fun | .inr (.inl p) => some p | _ => none

def fallback {A B J : Type} (xs : List (Bill A B J)) : List (J × ℝ) :=
  xs.filterMap fun | .inr (.inr p) => some p | _ => none

private theorem split (xs : List moneyRow) : (xs.map rateOf).sum=
    ((exterior xs).map (fun p => p.2*(p.1.fee idx:ℝ))).sum+
    ((interior xs).map (fun p => p.2*money p.1)).sum+
    2*((fallback xs).map (fun p => p.2*cash p.1)).sum := by
  induction xs with
  | nil => simp [exterior,interior,fallback]
  | cons x xs ih =>
    rcases x with a | a | a <;>
      simp only [List.map_cons,List.sum_cons,exterior,interior,fallback,List.filterMap_cons,value] at ih ⊢ <;>
      rw [ih] <;> ring

def exteriorBudget := ∑g : Member rows,NativeAssignedWeightedSlots.peak (arity q limit)
  (ledger (exterior bought)) g*budget q limit g

def interiorBudget := ∑j : NativeAssignedAtomStock.Index atoms eps,
  NativeAssignedWeightedSlots.peak unit (interior bought) j*mass j

def congestion := NativeAssignedSourceLoad.maximum (fallback bought)
local notation "totalSource" => (3+4*(C:ℝ)*(1+335/(ε:ℝ)))*(129*q.addresses.size:Nat)

theorem funded : ((pool).map (NativeAssignedOwnedForest.roads out eps C cp δ η)).sum≤
    exteriorBudget out eps C cp δ η+interiorBudget out eps C cp δ η+2*congestion out eps C cp δ η*totalSource := by
  have a := NativeAssignedOuterPurchases.charged (q:=q) (limit:=limit) (exterior bought)
  have b := NativeAssignedAtomStock.aggregate atoms eps (interior bought)
  have positive (j : I) : 0≤cash j := by
    unfold NativeAssignedSourceLedger.tariff
    cases h : (NativeGraftCombinedRoster.state atoms).trees.get j with
    | none => exact le_rfl
    | some t => exact (NativeAssignedSourceLedger.terms (ε:=ε) eps C cp j t h).2.2
  have c := NativeAssignedSourceLoad.bounded (fallback bought) cash positive
  rw [NativeAssignedSourceLedger.total_paid] at c
  have f := c.trans (mul_le_mul_of_nonneg_left (NativeGraftNormalizedSource.aggregate atoms C cp eps) (NativeAssignedSourceLoad.positive _))
  have sums := total out eps C cp δ η
  rw [split] at sums
  exact sums.trans (add_le_add (add_le_add a b)
    ((mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ)≤2)).trans_eq (mul_assoc ..).symm))

variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)
local notation "normalized" => (3+4*(C:ℝ)*(1+335/(ε0:ℝ)))*(129*q0.addresses.size:Nat)

private theorem combine (x n r a b f g v : ℝ) (program : x≤n+48*(r+4*g*v))
    (seams : r≤a+b+2*f*v) : x≤n+48*(a+b+(2*f+4*g)*v) := by
  rw [add_mul]
  linarith only [program,seams]

theorem input (compare : DecidableLE ℝ) : (NativeAssignedIndexedForest.failures built eps0 C cp δ η compare:ℝ)≤
    70*((95872*q0.addresses.size:Nat):ℝ)+48*(exteriorBudget built eps0 C cp δ η+interiorBudget built eps0 C cp δ η+
      (2*congestion built eps0 C cp δ η+4*NativeAssignedHostLedger.congestion built eps0 C cp δ η)*normalized) := by
  exact combine _ _ _ _ _ _ _ _ (NativeAssignedIndexedForest.input C cp δ η q0 limit0 ε0 eps0 compare)
    (funded built eps0 C cp δ η)

end UndirectedSSSP.NativeAssignedBridgeLedger
