import NativeSoftBodyPopulation
import NativeMemoryBodyVolume

/-! Actual sample and ticket populations in the grafted forest.
The sample count here is taken from the chronological interpreter output. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeSoftBodyActualVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Handle capacity)
open NativeCopiedRows (Copy)
open NativeSoftBodyPopulation (observed queries)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε)
local notation "D" => NativeMemoryGraft.run q limit ε eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table (G)
variable (δ ν : ℝ) (slot : Fin (NativeMemoryJobs.capacity q (NativeMemoryGraft.run q limit ε eps)))
variable (compare : DecidableLE ℝ)

theorem queries_at (j : Fin (G).bodyCount) :
    (queries q P D δ ν slot compare j).length<512*Accounting.blockSize q.addresses.size := by
  let hosts := (List.finRange q.addresses.size).filter (fun v => decide ((G).owner.get v=some j))
  have bound := NativeSoftBodyPopulation.bound q P D δ ν slot compare j
  have owned := HardeningPipeline.geometry_body_size (NativeGroupedSolve.prepared q P)
    (NativeGroupedSolve.positive q) (P).blockPositive (P).half (P).halfPositive
    (P).candidate (P).comparable (P).guard 0 (P).floor j
  change hosts.length<2*(P).half at owned
  have cap := NativeMemoryCapacity.run_capacity q limit ε eps
  have width := NativeRadialCompiler.half_block q.addresses.size
  change 2*(P).half=Accounting.blockSize q.addresses.size at width
  exact bound.trans_lt ((Nat.mul_le_mul_left hosts.length (show 8*(2*capacity q (D))≤512 by omega)).trans_lt (by
    rw [Nat.mul_comm 512,←width];exact Nat.mul_lt_mul_of_pos_right owned (by decide)))

theorem total :
    (observed q P D δ ν slot compare).length≤512*q.addresses.size := by
  have uniq := (NativeSoftBodyPopulation.unique q P D δ ν slot compare).map Copy.index_injective
  have bound := uniq.length_le_card
  simp only [List.length_map,Fintype.card_fin] at bound
  have cap := NativeMemoryCapacity.run_capacity q limit ε eps
  have mag : 8*(2*capacity q (D))≤512 := by omega
  exact bound.trans (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left q.addresses.size mag)

theorem tickets_at (j : Fin (G).bodyCount) :
    ((NativeSoftBodyMemory.bank q P D δ ν slot).bank.get j).length<448*Accounting.blockSize q.addresses.size := by
  have bound := NativeSoftBodyMemory.capacity_at q P D δ ν slot j
  have size := NativeBodyBoards.geometry_roster_size (NativeGroupedSolve.prepared q P)
    (NativeGroupedSolve.positive q) (P).blockPositive (P).half (P).halfPositive
    (P).candidate (P).comparable (P).guard (P).floor j
  have cap := NativeMemoryCapacity.run_capacity q limit ε eps
  have width := NativeRadialCompiler.half_block q.addresses.size
  change 2*(P).half=Accounting.blockSize q.addresses.size at width
  calc
    _ ≤ ((NativeBodyBoards.roster (T)).get j).length*64 := bound.trans (Nat.mul_le_mul_left _ (by omega))
    _ < (14*(P).half)*64 := Nat.mul_lt_mul_of_pos_right size (by decide)
    _ = 448*(2*(P).half) := by ring
    _ = _ := by rw [width]

end UndirectedSSSP.NativeSoftBodyActualVolume
