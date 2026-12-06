import NativeMemoryTreeVolume
import NativeColdGeometry

/-! Concrete DFS, Euler-index, and padded range-tape allocation bounds
on the final memory forest. These counts include virtual locations. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryIndexVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeCappedForest (ClockTree)
open OrderedCuts (rank)
open MarkTree (Site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}

theorem nodes (t : ClockTree) : NativeClockBlueprint.size t+1=2*rank.lpack t := by
  induction t with
  | vertex => rfl
  | join l w r il ir => simp only [NativeClockBlueprint.size,rank.lpack];omega

theorem tape (t : ClockTree) : 2^NativeColdLeaves.width t≤2*rank.lpack t := by
  have power := Nat.log2_self_le (n:=rank.lpack t) (Nat.ne_of_gt (NativeClockVolume.positive t))
  simpa only [NativeColdLeaves.width,Accounting.bits,Nat.pow_succ,Nat.mul_comm] using
    Nat.mul_le_mul_left 2 power

theorem bound (count : Nat) (trees : Nat→ClockTree) (f : ClockTree→Nat) (c : Nat)
    (each : ∀t,f t≤c*rank.lpack t) :
    ((List.range count).map (fun i => f (trees i))).sum≤
      c*((List.range count).map (fun i => rank.lpack (trees i))).sum :=
  NativeGraftTreeVolume.sum_bound _ _ _ c (fun i _ => each (trees i))

variable (q : mask.Quotient) (p : NativeGroupedSolve.Parameters) (limit : Nat)
  (η : ℝ≥0) (positive : 0<η) (δ ε ν : ℝ)
local notation "D" => NativeMemoryGraft.run q limit η positive
local notation "trees" => NativeMemoryJobs.trees q p D δ ε ν

theorem actual_nodes :
    ((List.range (D).count).map (fun i => NativeClockBlueprint.size (trees i))).sum≤209152*q.addresses.size := by
  have count := NativeMemoryTreeVolume.actual q p limit η positive δ ε ν
  have total := bound (D).count trees NativeClockBlueprint.size 2 (fun t => by have h:=nodes t;omega)
  omega

theorem actual_euler :
    ((List.range (D).count).map (fun i => NativeClockLCA.size (trees i))).sum≤418304*q.addresses.size := by
  have count := NativeMemoryTreeVolume.actual q p limit η positive δ ε ν
  have total := bound (D).count trees NativeClockLCA.size 4 (fun t => by have h:=NativeClockLCA.size_leaves t;omega)
  omega

theorem actual_tape :
    ((List.range (D).count).map (fun i => 2^NativeColdLeaves.width (trees i))).sum≤209152*q.addresses.size := by
  have count := NativeMemoryTreeVolume.actual q p limit η positive δ ε ν
  have total := bound (D).count trees (fun t => 2^NativeColdLeaves.width t) 2 tape
  omega

theorem allocated {A : Type*} (name : (i : Nat)→Site (trees i)→Option A) :
    ((List.range (D).count).map (fun i => (NativeColdLeaves.names (trees i) (name i)).toArray.size)).sum≤
      209152*q.addresses.size := by
  simpa only [Vector.size_toArray] using actual_tape q p limit η positive δ ε ν

end UndirectedSSSP.NativeMemoryIndexVolume
