import NativeAssignedGraftEmitter
import NativePreparedQuotedSelection

/-! The common logical body walk lifts through the actual configured row
book. Each copied passive edge retains its bands, ownership and tightness. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeAssignedGraftPassivePaths
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeRoles (Address)
open NativeMemoryJobs (Handle capacity roster)
open NativeBodyPaths (Leg Seed)
open NativeGraftPassivePaths (Witness)
open NativeAssignedGraftChoice (Chosen)
open RawRetirement (Protected)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "K" => capacity q D
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "steps" => NativePreparedQuotedSelection.Step q P D (cfg)

theorem converted {a b : Handle q D} {w : ℝ≥0}
    (old : NativeMemoryPassiveSelection.Step q P D delta epsilon 0 a w b) : steps a w b := by
  cases old with
  | edge r enabled =>
    exact .edge r ⟨(NativeAssignedGraftEmitter.registered q limit r).mpr enabled.stored,
      enabled.passive,enabled.virtualTail,enabled.virtualHead,enabled.body,enabled.selected,enabled.tight⟩

theorem extend {pick : Address N→Fin K} (chosen : Chosen q limit pick)
    {j : Fin (G).bodyCount} {x y : Address N} {w : ℝ≥0} (leg : Leg G j x w y)
    {a : Handle q D} (previous : Witness q (.mounted limit) pick x a) :
    ∃b : Handle q D,Witness q (.mounted limit) pick y b ∧ steps a w b := by
  obtain ⟨b,next,edge⟩ := NativeGraftPassivePaths.extend q (.mounted limit)
    (NativeAssignedGraftChoice.legacy q limit chosen).2.2.1 leg previous
  exact ⟨b,next,converted q limit edge⟩

theorem lift {pick : Address N→Fin K} (chosen : Chosen q limit pick)
    {j : Fin (G).bodyCount} {start : Fin N} {a : Handle q D}
    (root : Witness q (.mounted limit) pick ⟨start,.entry⟩ a)
    {y : Address N} (walk : Protected (Seed start) (Leg G j) y) :
    ∃b : Handle q D,Witness q (.mounted limit) pick y b ∧ Protected (·=a) steps b := by
  induction walk with
  | entry first => exact ⟨a,first.symm ▸ root,.entry rfl⟩
  | step _ edge ih =>
    obtain ⟨u,valid,before⟩ := ih
    obtain ⟨v,final,one⟩ := extend q limit chosen edge valid
    exact ⟨v,final,.step before one⟩

theorem roster_iff (a : Handle q D) :
    a∈roster q P D ↔ a∈(NativeCopiedReceipts.compiled L).tickets := by
  rw [NativeMemoryJobs.roster_exact]
  change _ ↔ a∈NativeCopiedRows.roster T (L).placement
  simp only [NativeCopiedRows.roster,List.mem_filter,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨declared,used⟩
    exact ⟨⟨a.role,declared,a.slot,by cases a; rfl⟩,used⟩
  · rintro ⟨⟨_,declared,_,rfl⟩,used⟩
    exact ⟨declared,used⟩

end UndirectedSSSP.NativeAssignedGraftPassivePaths
