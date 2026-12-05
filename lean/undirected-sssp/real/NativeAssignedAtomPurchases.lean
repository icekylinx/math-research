import NativeAssignedOuterForest
import NativeAssignedAtomStock

/-! Record ordinary strict-discovery gaps at the unmatched exterior
boundaries of the installed program, allowing either travel direction. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
namespace UndirectedSSSP.NativeAssignedAtomPurchases
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeAssignedOuterPurchases (word read)
open NativeAssignedPhysicalOffers (winner candidates inventory reverse)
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

local notation "atoms" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "slot" => NativeAssignedAtomStock.Slot atoms eps
local notation "port" => NativePhysicalAtomOffers.pair out eps (NativePhysicalAtomOffers.directory eps atoms)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "oldPts" => NativeCappedMemory.anchors q P D
local notation "money" => NativeAssignedAtomStock.price atoms eps
local notation "tick" => NativeAssignedAtomStock.row atoms eps

def bank (x y : Handle q D) : List (Offer G oldPts × slot) :=
  (port x y).attach.map fun r => (r.val,Classical.choose (NativeAssignedAtomStock.purchased atoms eps out x y r.val r.property))

theorem stored (x y : Handle q D) (z : Offer G oldPts × slot) (kept : z∈bank out eps x y) :
    z.1∈port x y ∧ (tick z.2).road.amount=z.1.road.amount ∧ z.1.src=x ∧ z.1.dst=y := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp kept
  exact ⟨r.property,Classical.choose_spec (NativeAssignedAtomStock.purchased atoms eps out x y r.val r.property)⟩

def both (x y : Handle q D) := bank out eps x y ++ (bank out eps y x).map fun z => (reverse z.1,z.2)
def selected (a b : H) := ((both out eps (copy a) (copy b)).head?).map Prod.snd

theorem found (a b : H) (s : slot) (chosen : selected out eps C cp a b=some s) :
    ((winner out eps C cp a b).road.amount:ℝ)≤money s := by
  obtain ⟨z,first,rfl⟩ := Option.map_eq_some_iff.mp chosen
  have ke := List.mem_of_head? first
  have paid (r : Offer G oldPts) (held : r∈candidates out eps (copy a) (copy b))
      (src : r.src=copy a) (dst : r.dst=copy b) (cost : (tick z.2).road.amount=r.road.amount) :
      ((winner out eps C cp a b).road.amount:ℝ)≤money z.2 := by
    have lb := NativeAssignedPhysicalOffers.cheaper out eps C cp a b r held src dst
    change ((winner out eps C cp a b).road.amount:ℝ)≤((tick z.2).road.amount:ℝ)
    exact_mod_cast lb.trans_eq cost.symm
  rcases List.mem_append.mp ke with fwd|rev
  · obtain ⟨held,cost,src,dst⟩ := stored out eps _ _ z fwd
    exact paid z.1 (List.mem_append_left _ (List.mem_append_right _ held)) src dst cost
  · obtain ⟨r,entry,rfl⟩ := List.mem_map.mp rev
    obtain ⟨held,cost,src,dst⟩ := stored out eps _ _ r entry
    exact paid (reverse r.1) (List.mem_append_right _ (List.mem_map_of_mem held)) dst src cost

variable (δ : ℝ≥0) (η : ℝ)
local notation "store" => inventory out eps C cp δ η
local notation "paid" => adjacent base (buckets store)
local notation "outer" => read out eps C cp
local notation "selectedAt" => selected out eps C cp

def pending (i : Fin f.roots.size) := (word out eps C cp δ η i).filter (fun e => (outer e.2.1 e.2.2).isNone)
def hits (i : Fin f.roots.size) : List (slot × ℝ) := (pending out eps C cp δ η i).filterMap fun e =>
  (selectedAt e.2.1 e.2.2).map (fun s => (s,e.1⁻¹))
def remainder (i : Fin f.roots.size) : ℝ :=
  ((((pending out eps C cp δ η i).filter (fun e => (selectedAt e.2.1 e.2.2).isNone))).map
    (fun e => ((paid e.2.1 e.2.2).amount:ℝ)/e.1)).sum

theorem compareOne (i : Fin f.roots.size) (e : ℝ×H×H) (appears : e∈word out eps C cp δ η i) (s : slot) (read : selectedAt e.2.1 e.2.2=some s) :
      ((paid e.2.1 e.2.2).amount:ℝ)/e.1≤e.1⁻¹*money s := by
    have actual := NativeAssignedOuterPurchases.purchase out eps C cp δ η i e appears
    have h := (show ((paid e.2.1 e.2.2).amount:ℝ)≤((winner out eps C cp e.2.1 e.2.2).road.amount:ℝ) by exact_mod_cast actual).trans
      (found out eps C cp e.2.1 e.2.2 s read)
    have pos := NativeAssignedOuterPurchases.width out eps C cp δ η i e appears
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr pos.le)

theorem local_cost (i : Fin f.roots.size) :
    NativeAssignedOuterPurchases.residual out eps C cp δ η i≤
      ((hits out eps C cp δ η i).map (fun p => p.2*money p.1)).sum+remainder out eps C cp δ η i := by
  let due := fun e : ℝ×H×H => ((paid e.2.1 e.2.2).amount:ℝ)/e.1
  have all (xs : List (ℝ×H×H)) (valid : ∀e∈xs,e∈word out eps C cp δ η i) :
      (xs.map due).sum≤((xs.filterMap fun e => (selectedAt e.2.1 e.2.2).map (fun s => (s,e.1⁻¹))).map
        (fun p => p.2*money p.1)).sum+
      ((xs.filter (fun e => (selectedAt e.2.1 e.2.2).isNone)).map due).sum := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have rest := ih (fun u h => valid u (List.mem_cons_of_mem _ h))
      cases h : selectedAt e.2.1 e.2.2 with
      | none =>
        simp only [List.filterMap_cons,h,Option.map_none,List.filter_cons,Option.isNone_none,ite_true,List.map_cons,List.sum_cons]
        linarith only [rest]
      | some s =>
        have one := compareOne out eps C cp δ η i e (valid e List.mem_cons_self) s h
        simp only [List.filterMap_cons,h,Option.map_some,List.filter_cons,Option.isNone_some,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons]
        linarith only [one,rest]
  exact all (pending out eps C cp δ η i) (fun _ h => (List.mem_filter.mp h).1)

end UndirectedSSSP.NativeAssignedAtomPurchases
