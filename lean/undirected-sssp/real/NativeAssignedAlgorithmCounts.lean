import NativeAssignedAlgorithm
import NativePreparedQuotedPopulation
import NativeAssignedMountedPopulation
import NativeMountedOfferVolume

/-! Population bounds for the actual input-facing home agenda.
The observed list is read from its opened records. Calendar notification
and registered-tree counts use that same mounted configuration. These
counts do not include the still-explicit donor and template costs. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAlgorithmCounts
open scoped NNReal
open ExecutableFrontend (InputEdges)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (capacity Forest)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeCopiedRows (Copy)
open OrderedCuts (rank)

private theorem leaves_positive (t : NativeCappedForest.ClockTree) : 1≤rank.lpack t := by
  induction t with
  | vertex => exact le_rfl
  | join l w r il ir => simp only [rank.lpack];omega

private theorem roots_below {N : Nat} (d : Forest N) : d.count≤NativeMemoryCallbackVolume.population d := by
  have each (xs : List Nat) : xs.length≤(xs.map (fun i => rank.lpack (d.trees i))).sum := by
    induction xs with
    | nil => exact le_rfl
    | cons i xs ih =>
      have first := leaves_positive (d.trees i)
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  simpa only [List.length_range,NativeMemoryCallbackVolume.population] using each (List.range d.count)

variable {n m : Nat} (es : InputEdges n m ℝ≥0) (s : Fin n) (limit : Nat)
local notation "q" => (ExecutableFrontend.sourceMask es s).quotient
local notation "N" => (q).addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "D" => NativeAssignedGraftChoice.forest (q) limit
local notation "cfg" => NativeAssignedGraftChoice.configuration (q) limit
local notation "L" => NativeAssignedGraftChoice.layout (q) limit
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "fees" => NativeMemoryGraft.prices (q) delta
local notation "forest" => NativeGraftedClocks.run (q) limit delta
local notation "route" => NativeAssignedAlgorithm.routes es s limit
variable (compare : DecidableLE ℝ)

def events := (NativeAssignedAlgorithm.run es s limit compare).opened.flatMap
  (NativePreparedQuotedPopulation.handles (q) (P) (D) (cfg) (route))

theorem reference :
    events es s limit compare=NativePreparedQuotedPopulation.observed (q) (P) (D) (cfg) (route) compare := by
  unfold events NativePreparedQuotedPopulation.observed
  rw [(NativeAssignedAlgorithm.archive es s limit compare).1]

theorem unique : (events es s limit compare).Nodup := by
  rw [reference]
  exact NativePreparedQuotedPopulation.unique (q) (P) (D) (cfg) (route) compare

theorem callbacks : (events es s limit compare).length≤512*N := by
  have bound : (events es s limit compare).length≤8*N*(2*capacity (q) (D)) := by
    rw [reference]
    exact NativePreparedQuotedPopulation.total (q) (P) (D) (cfg) (route) compare
  have copies : 2*capacity (q) (D)≤64 := NativeMountedMemorySlotBounds.doubled (fees) (forest) positive
  exact bound.trans ((Nat.mul_le_mul_left (8*N) copies).trans_eq (by ring))

theorem input_callbacks : (events es s limit compare).length≤512*n :=
  (callbacks es s limit compare).trans (Nat.mul_le_mul_left 512 (q).addresses.size_le)

def queries (j : Fin (geometry (q) (P)).bodyCount) :=
  (events es s limit compare).filter (fun a => decide ((geometry (q) (P)).owner.get a.site=some j))

theorem body_callbacks (j : Fin (geometry (q) (P)).bodyCount) :
    (queries es s limit compare j).length<512*Accounting.blockSize N := by
  let hosts := (List.finRange N).filter (fun v => decide ((geometry (q) (P)).owner.get v=some j))
  have bound := NativePreparedQuotedPopulation.bound (q) (P) (D) (cfg) (route) compare j
  have same : queries es s limit compare j=NativePreparedQuotedPopulation.queries (q) (P) (D) (cfg) (route) compare j := by
    unfold queries NativePreparedQuotedPopulation.queries
    rw [reference]
  rw [←same] at bound
  have owned := HardeningPipeline.geometry_body_size (NativeGroupedSolve.prepared (q) (P))
    (NativeGroupedSolve.positive (q)) (P).blockPositive (P).half (P).halfPositive
    (P).candidate (P).comparable (P).guard 0 (P).floor j
  change hosts.length<2*(P).half at owned
  have copies : 2*capacity (q) (D)≤64 := NativeMountedMemorySlotBounds.doubled (fees) (forest) positive
  have width := NativeRadialCompiler.half_block N
  change 2*(P).half=Accounting.blockSize N at width
  exact bound.trans_lt ((Nat.mul_le_mul_left hosts.length (show 8*(2*capacity (q) (D))≤512 by omega)).trans_lt (by
    rw [Nat.mul_comm 512,←width]
    exact Nat.mul_lt_mul_of_pos_right owned (by decide)))

theorem tickets : (R).tickets.length≤448*N := by
  have bound : (R).tickets.length≤7*N*(2*capacity (q) (D)) :=
    NativePreparedQuotedPopulation.tickets (q) (P) (D) (cfg)
  have copies : 2*capacity (q) (D)≤64 := NativeMountedMemorySlotBounds.doubled (fees) (forest) positive
  exact bound.trans ((Nat.mul_le_mul_left (7*N) copies).trans_eq (by ring))

theorem roots : (D).count≤1556*N :=
  (roots_below (D)).trans (NativeMountedCopyVolume.forest (fees) (forest) positive)

theorem calendar :
    let out := NativeAssignedAlgorithm.run es s limit compare
    out.carry.cursor.delivered≤896*n ∧ out.carry.cursor.reads≤1556*n := by
  have work := NativeAssignedAlgorithm.seed_work es s limit compare
  have count := tickets es s limit
  have bound := roots es s limit
  have original := (q).addresses.size_le
  constructor <;> omega

theorem quotes : (NativeAssignedAlgorithm.offers es s limit).length≤3527296*n :=
  (NativeAssignedMountedAnchorWork.offer_count (fees) (forest) positive epsilon).trans
    (Nat.mul_le_mul_left 3527296 (q).addresses.size_le)

theorem registered_trees : ((L).jobs.map (fun j => rank.lpack j.original.tree)).sum≤332416*n :=
  (NativeAssignedMountedPopulation.registered (fees) (forest) positive epsilon).trans
    (Nat.mul_le_mul_left 332416 (q).addresses.size_le)

end UndirectedSSSP.NativeAssignedAlgorithmCounts
