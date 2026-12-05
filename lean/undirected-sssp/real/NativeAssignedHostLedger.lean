import NativeAssignedHostStock
import NativeAssignedOwnedForest

/-! Debit the actual normalized native host supporting each paid pair of
physical extremes. The population multiplier is computed from the resulting
receipt list over all roots and all positive owned containers. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedHostLedger
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRestrictions (Node)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeGraftInnerSources (Shape old)
open NativeGraftPacketHosts (host)
open NativeRegularExtremes (Frame)
open NativeCappedForest (ClockTree)
open NativeSoftBodyPacketSites (Packet tick)
open NativeMixedFrameBoundaries (packets packetCost bridges)
open AffordablePlacement (Container)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees)
  (eps : 0<ε) (C : Nat) (cp : 0<C) (δ : ℝ≥0) (η : ℝ) (i : Fin f.roots.size)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "src" => (0 : Fin (capacity q fresh))
local notation "valid" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "first" => NativeAssignedRegularExecution.family q P fresh δ src valid δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "lanes" => NativeLaneAnchors.tree micro ((first).trees i.val)
local notation "frame" => NativeAssignedPromotedJobs.frames q P fresh δ src valid δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ src valid δ.coe_nonneg large η micro np
local notation "tag" => NativeFiberJobs.handle Y T
local notation "own" => NativeAssignedPromotedOwners.Owns q P fresh δ src valid δ.coe_nonneg large η
local notation "phases" => NativeAssignedPromotedOwners.ticks q P fresh δ src valid δ.coe_nonneg large η micro
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "rows" => fun pkt : Packet lanes =>
  NativeAssignedPromotedSourceBills.selected out eps C cp δ src valid δ.coe_nonneg large η micro i.val (tick pkt)

local notation "store" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "fare" => fun x y => (adjacent base (buckets store) x y).amount
local notation "entries" => NativeAssignedPromotedPacketAccounts.entries out eps C cp δ η i
local notation "cost" => packetCost fare (frame i.val) (tag i)
local notation "allC" => NativeAssignedOwnedProgram.owners ((fresh).trees i.val)
local notation "S" => NativeAssignedHostStock.Slot bank C cp
local notation "atS" => NativeAssignedHostStock.item bank C cp
local notation "price" => NativeAssignedHostStock.price bank C cp
local notation "pool" => List.finRange f.roots.size

def debit (c : Container ((fresh).trees i.val)) := ((entries c).map cost).sum
local notation "due" => debit out eps C cp δ η i

def Covers (c : Container ((fresh).trees i.val)) (j : S) :=
  (atS j).2.level.now.tape.unit=c.height ∧ (∀p∈entries c,∀a∈rows p,old q (origin (copy a))∈(atS j).2.source.tree.leaves) ∧
    due c≤4*price j

theorem checked (c : Container ((fresh).trees i.val)) (live : 0<c.height ∧ due c≠0) :
    ∃j : S,Covers out eps C cp δ η i c j := by
  obtain ⟨t,on,h,stock,fee,contains,paid⟩ := (NativeAssignedPromotedPacketAccounts.issued out eps C cp δ η i c store live.1).resolve_left live.2
  obtain ⟨r,registered⟩ := NativePreplacementHostBills.stored bank eps t on
  obtain ⟨j,eq⟩ := NativeAssignedHostStock.stored bank C cp r registered h stock
  refine ⟨j,?_⟩
  unfold Covers NativeAssignedHostStock.price
  rw [eq]
  exact ⟨fee,contains,paid⟩

def claim (c : Container ((fresh).trees i.val)) : Option S := by
  classical
  exact if live : 0<c.height ∧ due c≠0 then some (Classical.choose (checked out eps C cp δ η i c live)) else none

local notation "receipt" => claim out eps C cp δ η i

theorem authentic (c : Container ((fresh).trees i.val)) (j : S) (recorded : receipt c=some j) :
    Covers out eps C cp δ η i c j := by
  unfold claim at recorded
  split at recorded
  next live =>
    cases Option.some.inj recorded
    exact Classical.choose_spec (checked out eps C cp δ η i c live)
  next => contradiction

def accounts : List (S × ℝ) := (((allC).toList.filterMap receipt).map (fun j => (j,1)))

theorem per_root : NativeAssignedOwnedForest.packetsAt out eps C cp δ η i≤
    4*((accounts out eps C cp δ η i).map fun entry => entry.2*price entry.1).sum := by
  classical
  have missing (c : Container ((fresh).trees i.val)) (pos : 0<c.height) (no : receipt c=none) : due c=0 := by
    by_contra paid
    simp only [claim,dite_eq_left (show 0<c.height ∧ due c≠0 from ⟨pos,paid⟩)] at no
    contradiction
  have add (xs : List (Container ((fresh).trees i.val))) (positive : ∀c∈xs,0<c.height) :
      (xs.map due).sum≤4*((xs.filterMap receipt).map price).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have rest := ih (fun c h => positive c (List.mem_cons_of_mem _ h))
      cases eq : receipt x with
      | none =>
        simp only [List.filterMap_cons,eq,List.map_cons,List.sum_cons,missing x (positive x List.mem_cons_self) eq,zero_add]
        exact rest
      | some j =>
        simp only [List.filterMap_cons,eq,List.map_cons,List.sum_cons,mul_add]
        exact add_le_add (authentic out eps C cp δ η i x j eq).2.2 rest
  have paid := add (allC).toList (fun c h => (NativeAssignedOwnedProgram.in_owners c).mp (Finset.mem_toList.mp h))
  rw [←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at paid
  have bills : NativeAssignedOwnedForest.packetsAt out eps C cp δ η i=(allC).sum due := by
    unfold NativeAssignedOwnedForest.packetsAt
    apply Finset.sum_congr rfl
    intro c _
    rfl
  rw [bills]
  simp only [accounts,List.map_map,Function.comp_def,one_mul]
  exact paid

def trace := (pool).flatMap (accounts out eps C cp δ η)
def congestion := NativeAssignedSourceLoad.maximum (trace out eps C cp δ η)

theorem funded : ((pool).map (NativeAssignedOwnedForest.packetsAt out eps C cp δ η)).sum≤
    4*congestion out eps C cp δ η*((3+4*(C:ℝ)*(1+335/(ε:ℝ)))*(129*q.addresses.size:Nat)) := by
  let value := fun p : S × ℝ => p.2*price p.1
  have all (xs : List (Fin f.roots.size)) : (xs.map (NativeAssignedOwnedForest.packetsAt out eps C cp δ η)).sum≤
      4*(((xs.flatMap (accounts out eps C cp δ η)).map value).sum) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,mul_add]
      exact add_le_add (per_root out eps C cp δ η x) ih
  have stock := (NativeAssignedHostStock.total bank C cp eps).trans (NativeGraftNormalizedSource.aggregate bank C cp eps)
  have counts := NativeAssignedSourceLoad.bounded (trace out eps C cp δ η) price (NativeAssignedHostStock.positive bank C cp eps)
  have aggregate := counts.trans (mul_le_mul_of_nonneg_left stock (NativeAssignedSourceLoad.positive _))
  exact (all pool).trans ((mul_le_mul_of_nonneg_left aggregate (by norm_num : (0:ℝ)≤4)).trans_eq (mul_assoc ..).symm)

variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)

theorem input : ((List.finRange (F).roots.size).map (NativeAssignedOuterForest.credit built eps0 C cp δ η)).sum ≤
    70*((95872*q0.addresses.size:Nat):ℝ)+48*(((List.finRange (F).roots.size).map
      (NativeAssignedOwnedForest.roads built eps0 C cp δ η)).sum+
      4*congestion built eps0 C cp δ η*((3+4*(C:ℝ)*(1+335/(ε0:ℝ)))*(129*q0.addresses.size:Nat))) := by
  have all := NativeAssignedOwnedForest.input C cp δ η q0 limit0 ε0 eps0
  have hosts := funded built eps0 C cp δ η
  exact all.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hosts) (by norm_num : (0:ℝ)≤48)))

end UndirectedSSSP.NativeAssignedHostLedger
