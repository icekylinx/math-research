import NativeAssignedOwnedProgram
import NativeAssignedOuterForest

/-! Sum the actual compiled credits over the complete two-pass forest.
The packet term keeps the original positive physical owner of every debit. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedOwnedForest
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
  (eps : 0<ε) (C : Nat) (cp : 0<C) (δ : ℝ≥0) (η : ℝ)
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
local notation "frame" => NativeAssignedPromotedJobs.frames q P fresh δ src valid δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ src valid δ.coe_nonneg large η micro np
local notation "tag" => NativeFiberJobs.handle Y T
local notation "own" => NativeAssignedPromotedOwners.Owns q P fresh δ src valid δ.coe_nonneg large η
local notation "phases" => NativeAssignedPromotedOwners.ticks q P fresh δ src valid δ.coe_nonneg large η micro
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "store" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "fare" => fun x y => (adjacent base (buckets store) x y).amount
local notation "pool" => List.finRange f.roots.size
local notation "credit" => NativeAssignedOuterForest.credit out eps C cp δ η

def roads (i : Fin f.roots.size) := bridges fare (frame i.val) (tag i)

def packetsAt (i : Fin f.roots.size) :=
  ∑ c∈NativeAssignedOwnedProgram.owners ((fresh).trees i.val),
    ((NativeAssignedPromotedPacketAccounts.entries out eps C cp δ η i c).map
      (packetCost fare (frame i.val) (tag i))).sum

theorem total : ((pool).map credit).sum ≤
    70*(((pool).map (fun i => OrderedCuts.rank.lpack ((Y).trees i.val))).sum:ℝ)+
    48*(((pool).map (roads out eps C cp δ η)).sum+((pool).map (packetsAt out eps C cp δ η)).sum) := by
  let population := fun i : Fin f.roots.size => OrderedCuts.rank.lpack ((Y).trees i.val)
  let travel := roads out eps C cp δ η
  let bills := packetsAt out eps C cp δ η
  have combined (xs : List (Fin f.roots.size)) : (xs.map credit).sum ≤
      70*((xs.map population).sum:ℝ)+48*((xs.map travel).sum+(xs.map bills).sum) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have one := NativeAssignedOwnedProgram.program out eps C cp δ η x store
      change credit x ≤ 70*(population x:ℝ)+48*(travel x+bills x) at one
      simp only [List.map_cons,List.sum_cons,Nat.cast_add]
      linarith only [one,ih]
  exact combined pool

variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)

theorem input : ((List.finRange (F).roots.size).map (NativeAssignedOuterForest.credit built eps0 C cp δ η)).sum ≤
    70*((95872*q0.addresses.size:Nat):ℝ)+
    48*(((List.finRange (F).roots.size).map (roads built eps0 C cp δ η)).sum+
        ((List.finRange (F).roots.size).map (packetsAt built eps0 C cp δ η)).sum) := by
  have all := total built eps0 C cp δ η
  have pop := NativeAssignedTreeVolume.actual q0 η limit0 ε0 eps0 C cp δ
  exact all.trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pop) (by norm_num : (0:ℝ)≤70)) le_rfl)

end UndirectedSSSP.NativeAssignedOwnedForest
