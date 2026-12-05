import NativeAssignedMountedService
import NativeAssignedTreeVolume
import NativeMountedCopyVolume

/-! Count the installed regular and promoted placement passes on the
mounted ordinary forest. Only roots with a nonempty callback roster
reach the registered job list. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedMountedPopulation
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity)
open OrderedCuts (rank)

private theorem filtered {A B : Type*} (read : A→Option B) (weight : A→Nat) (cost : B→Nat)
    (ok : ∀a b, read a=some b → cost b=weight a) (xs : List A) :
    ((xs.filterMap read).map cost).sum≤(xs.map weight).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases atA : read a with
    | none =>
      simp only [List.filterMap_cons,atA,List.map_cons,List.sum_cons]
      omega
    | some b =>
      simp only [List.filterMap_cons,atA,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (ok a b atA).le ih

private theorem castSum {A : Type*} (read : A→Nat) (xs : List A) :
    (xs.map (fun a => (read a:ℝ))).sum=((xs.map read).sum:Nat) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {limit : Nat} {p : Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : Bank q limit p index ε}
  (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "cfg" => NativeAssignedMountedService.configuration fees f eps η
local notation "L" => NativeAssignedMountedService.layout fees f eps η
local notation "good" => NativeAssignedMountedRows.mounted_root fees f eps
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "micro" => NativeMemoryRegistration.micro q
local notation "mp" => NativeMemoryRegistration.micro_positive q
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "J" => NativeCopiedForest.Job N (2*capacity q D) (D).count

theorem family : ((List.finRange (D).count).map (fun i => rank.lpack ((cfg).family.trees i.val))).sum≤332416*N := by
  have combined := NativeAssignedTreeVolume.final q P D (ε:ℝ) 0 good ε.coe_nonneg guard η micro mp
  have pop := NativeMountedCopyVolume.forest fees f eps
  have roster := NativeMountedCopyVolume.roster fees f eps P
  have cap := Nat.mul_le_mul_left (8*N) (NativeMountedMemorySlotBounds.capacity fees f eps)
  apply combined.trans
  omega

theorem registered : ((L).jobs.map (fun j => rank.lpack j.original.tree)).sum≤332416*N := by
  let read := NativeFiberJobs.rootJob (cfg).family T (L).source
  let weight := fun i : Fin (D).count => rank.lpack ((cfg).family.trees i.val)
  let cost := fun j : J => rank.lpack j.original.tree
  have ok (i : Fin (D).count) (j : J) (hit : read i=some j) : cost j=weight i := by
    obtain ⟨stops,stored,rfl⟩ := (NativeFiberJobs.shape ..).mp hit
    rfl
  exact (filtered read weight cost ok (List.finRange (D).count)).trans (family fees f eps η)

theorem real : ((L).jobs.map (fun j => (rank.lpack j.original.tree:ℝ))).sum≤332416*(N:ℝ) := by
  rw [castSum (fun j : J => rank.lpack j.original.tree)]
  exact_mod_cast registered fees f eps η

end UndirectedSSSP.NativeAssignedMountedPopulation
