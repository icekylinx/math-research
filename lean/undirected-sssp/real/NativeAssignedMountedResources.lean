import NativePreparedQuotedBankSize
import NativeAssignedMountedPopulation
import NativeMemoryIndexVolume
import NativeMemoryRootCost

/-! Actual configured body heaps and the shared mounted tree arrays.
The logarithmic bound uses the real body roster, and the allocation
counts use the same promoted trees that the root compiler receives. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedMountedResources
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity)
open OrderedCuts (rank)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "cfg" => NativeAssignedMountedService.configuration fees f eps η
local notation "L" => NativeAssignedMountedService.layout fees f eps η
local notation "bodies" => NativePreparedQuotedLayout.bank q P D (cfg)
local notation "addr" => NativeCopiedForest.addressing (L).source

theorem tickets_at (j : Fin (G).bodyCount) :
    ((bodies).bank.get j).length<448*Accounting.blockSize N := by
  have bound := NativePreparedQuotedBankSize.body q P D (cfg) j
  have size := NativeBodyBoards.geometry_roster_size (NativeGroupedSolve.prepared q P)
    (NativeGroupedSolve.positive q) (P).blockPositive (P).half (P).halfPositive
    (P).candidate (P).comparable (P).guard (P).floor j
  have cap := NativeMountedMemorySlotBounds.doubled fees f eps
  have width := NativeRadialCompiler.half_block N
  change 2*(P).half=Accounting.blockSize N at width
  calc
    _≤((NativeBodyBoards.roster (T)).get j).length*64 :=
      bound.trans (Nat.mul_le_mul_left _ cap)
    _<(14*(P).half)*64 := Nat.mul_lt_mul_of_pos_right size (by decide)
    _=448*(2*(P).half) := by ring
    _=_ := by rw [width]

theorem positions : (NativeSoftBodyPositions.entries (bodies)).length≤448*N := by
  have bound := NativePreparedQuotedBankSize.positions q P D (cfg)
  have cap := Nat.mul_le_mul_left (7*N) (NativeMountedMemorySlotBounds.doubled fees f eps)
  exact bound.trans (cap.trans_eq (by ring))

theorem logarithm (j : Fin (G).bodyCount) :
    Accounting.bits (((bodies).bank.get j).length)+1≤11*Accounting.L N := by
  have first := LocalCosts.bits_mono (tickets_at fees f eps η j).le
  have sized : Accounting.bits (448*Accounting.blockSize N)≤Accounting.L N+9 := by
    have h := SSSP.OrderedGrouping.Costs.multiplicity_bits N 448
    exact (LocalCosts.bits_mono (show 448*Accounting.blockSize N≤2+448*Accounting.blockSize N by omega)).trans
      (by simpa [Accounting.bits] using h)
  have positive : 1≤Accounting.L N := Accounting.iter_pos 4 _
  omega

private theorem iteration_mono {a b : Nat} (le : a≤b) (k : Nat) :
    Accounting.iterBits k a≤Accounting.iterBits k b := by
  induction k with
  | zero => exact Nat.add_le_add_right le 2
  | succ k ih => exact LocalCosts.bits_mono ih

theorem original_logarithm (j : Fin (G).bodyCount) :
    Accounting.bits (((bodies).bank.get j).length)+1≤11*Accounting.L n :=
  (logarithm fees f eps η j).trans
    (Nat.mul_le_mul_left 11 (iteration_mono q.addresses.size_le 4))

theorem heap_width (dir : NativeSoftBodyPositions.Directory (addr) (bodies))
    (j : Fin (G).bodyCount) :
    (dir.menu (some j)).entries.size<448*Accounting.blockSize N := by
  rw [NativePreparedQuotedBankSize.menu q P D (cfg) dir j]
  exact tickets_at fees f eps η j

theorem heap_logarithm (dir : NativeSoftBodyPositions.Directory (addr) (bodies))
    (j : Fin (G).bodyCount) :
    Accounting.bits ((dir.menu (some j)).entries.size)+1≤11*Accounting.L N := by
  rw [NativePreparedQuotedBankSize.menu q P D (cfg) dir j]
  exact logarithm fees f eps η j

private theorem sum_bound (weight : NativeCappedForest.ClockTree→Nat) (c : Nat)
    (bound : ∀t,weight t≤c*rank.lpack t) :
    ((List.finRange (D).count).map (fun i => weight ((cfg).family.trees i.val))).sum≤
      c*((List.finRange (D).count).map (fun i => rank.lpack ((cfg).family.trees i.val))).sum := by
  have each (xs : List (Fin (D).count)) :
      (xs.map (fun i => weight ((cfg).family.trees i.val))).sum≤
        c*(xs.map (fun i => rank.lpack ((cfg).family.trees i.val))).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (bound _) ih
  exact each _

theorem nodes :
    ((List.finRange (D).count).map (fun i => NativeClockBlueprint.size ((cfg).family.trees i.val))).sum≤664832*N := by
  have total := sum_bound fees f eps η NativeClockBlueprint.size 2 (fun t => by
    have h := NativeMemoryIndexVolume.nodes t
    omega)
  have size := NativeAssignedMountedPopulation.family fees f eps η
  omega

theorem euler :
    ((List.finRange (D).count).map (fun i => NativeClockLCA.size ((cfg).family.trees i.val))).sum≤1329664*N := by
  have total := sum_bound fees f eps η NativeClockLCA.size 4 (fun t => by
    have h := NativeClockLCA.size_leaves t
    omega)
  have size := NativeAssignedMountedPopulation.family fees f eps η
  omega

theorem tape :
    ((List.finRange (D).count).map (fun i => 2^NativeColdLeaves.width ((cfg).family.trees i.val))).sum≤664832*N := by
  have total := sum_bound fees f eps η (fun t => 2^NativeColdLeaves.width t) 2 NativeMemoryIndexVolume.tape
  have size := NativeAssignedMountedPopulation.family fees f eps η
  omega

end UndirectedSSSP.NativeAssignedMountedResources
