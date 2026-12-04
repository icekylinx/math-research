import NativeMemoryRetainedIndex
import NativeMemorySparseQueries
import NativeGraftTreeVolume

/-! Sum the concrete sparse-index comparison and doubling-array counters
over the actual occupied body/root runs.  Physical coordinate extraction,
shared RMQ construction and linear array maps have separate ledgers. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemorySparseSetup
open NativeVirtualParents (Times assemble)
open NativeClockQueries (Anchor sortAnchors candidates)
open NativeMemoryTargets (byBody byRoot rows)
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeRoles (Table)
open OrderedCuts (Location)
open MarkTree (Site)
open scoped NNReal

def localWork {A : Type*} {g : ClockTree} (idx : NativeClockLCA.Index g) (times : Times g)
    (source : List (A × Site g)) : Nat :=
  let sorted := sortAnchors source
  let nodes := candidates idx sorted.1
  let assembly := assemble times nodes
  let cache := NativeMemoryRetainedIndex.compile (NativeMemoryAssemblyIndex.source times nodes)
  sorted.2+assembly.sortComparisons+assembly.duplicateTests+assembly.parents.comparisons+
    cache.comparisons+cache.reads+cache.writes

theorem local_bound {A : Type*} {g : ClockTree} (idx : NativeClockLCA.Index g)
    (ready : idx=NativeClockLCA.prepare g) (times : Times g) (source : List (A × Site g))
    (size cap : Nat) (positive : 1≤size) (count : source.length≤size) (fits : size≤cap) :
    localWork idx times source≤size*(12*Accounting.bits (2*cap)+8) := by
  let sorted := sortAnchors source
  let nodes := candidates idx sorted.1
  let assembly := assemble times nodes
  let cache := NativeMemoryRetainedIndex.compile (NativeMemoryAssemblyIndex.source times nodes)
  let depth := Accounting.bits (2*cap)
  have sortedLength : sorted.1.length=source.length :=
    (NativeClockQueries.sortAnchors_perm source).length_eq.trans (List.length_map _)
  have roster : nodes.length≤2*size := by
    dsimp only [nodes]
    rw [ready,NativeClockQueries.candidates_eq]
    have h := NativeVirtualRosters.nodeRoster_size NativeVirtualRosters.lca (sorted.1.map Anchor.site)
    simp only [List.length_map,sortedLength] at h
    omega
  have boundNodes : nodes.length≤2*cap := roster.trans (Nat.mul_le_mul_left 2 fits)
  have sortedCost : sorted.2≤size*depth := by
    have sufficient : (source.map NativeClockQueries.anchor).length≤2^Accounting.bits source.length := by
      rw [List.length_map]
      exact Nat.lt_log2_self.le
    have h := SSSP.OrderedGrouping.Costs.sort_comparisons
      (fun a b : Anchor A g => decide (a.pos≤b.pos)) (Accounting.bits source.length)
      (source.map NativeClockQueries.anchor) sufficient
    change sorted.2≤(source.map NativeClockQueries.anchor).length*Accounting.bits source.length at h
    rw [List.length_map] at h
    exact h.trans (Nat.mul_le_mul count (LocalCosts.bits_mono (by omega)))
  obtain ⟨sorting,duplicates,pops,kept⟩ := NativeVirtualParents.assemble_work times nodes
  have nodeSort : assembly.sortComparisons≤(2*size)*depth :=
    sorting.trans (Nat.mul_le_mul roster (LocalCosts.bits_mono boundNodes))
  have duplicateBound : assembly.duplicateTests≤2*size := by
    change assembly.duplicateTests=nodes.length-1 at duplicates
    omega
  have stackBound : assembly.parents.comparisons≤4*size := by
    change assembly.parents.comparisons≤2*assembly.nodes.length at pops
    change assembly.nodes.length≤nodes.length at kept
    omega
  have retained : assembly.parents.rows.length≤2*size := by
    have eq := congrArg List.length (NativeVirtualParents.assemble_rows times nodes)
    rw [List.length_map] at eq
    change assembly.parents.rows.length=assembly.nodes.length at eq
    change assembly.nodes.length≤nodes.length at kept
    omega
  have indexCost := NativeMemoryRetainedIndex.work (NativeMemoryAssemblyIndex.source times nodes)
  change cache.comparisons+cache.reads+cache.writes≤
    (4*assembly.parents.rows.length+1)*Accounting.bits assembly.parents.rows.length+assembly.parents.rows.length at indexCost
  have indexBound : cache.comparisons+cache.reads+cache.writes≤(9*size)*depth+2*size := by
    have bits := LocalCosts.bits_mono (retained.trans (Nat.mul_le_mul_left 2 fits))
    have factors : 4*assembly.parents.rows.length+1≤9*size := by omega
    have product := Nat.mul_le_mul factors bits
    change (4*assembly.parents.rows.length+1)*Accounting.bits assembly.parents.rows.length≤(9*size)*depth at product
    omega
  change sorted.2+assembly.sortComparisons+assembly.duplicateTests+assembly.parents.comparisons+
    cache.comparisons+cache.reads+cache.writes≤size*(12*depth+8)
  calc
    _ ≤ size*depth+(2*size)*depth+2*size+4*size+(9*size)*depth+2*size := by omega
    _ = _ := by ring

variable {n m N b c : Nat} {es : ExecutableFrontend.InputEdges n m ℝ≥0} {s : Fin n}
  {mask : ExecutableFrontend.SourceMask es s} {trees : Nat → ClockTree}

def groupWork (whereAt : Copy N c → Location trees) (group : BodyRootVolume.Run (Copy N c)) : Nat :=
  localWork (NativeClockLCA.prepare (trees (whereAt group.first).tree))
    (NativeMemorySparseBody.intervals _) (rows whereAt group)

theorem group_bound (whereAt : Copy N c → Location trees) (group : BodyRootVolume.Run (Copy N c))
    (cap : Nat) (fits : group.members.length≤cap) :
    groupWork whereAt group≤group.members.length*(12*Accounting.bits (2*cap)+8) :=
  local_bound _ rfl _ _ group.members.length cap (by simp [BodyRootVolume.Run.members])
    (List.length_filterMap_le ..) fits

def rootWork (whereAt : Copy N c → Location trees) (source : List (Copy N c)) : Nat :=
  ((byRoot whereAt source).1.map (groupWork whereAt)).sum

theorem roots_bound (whereAt : Copy N c → Location trees) (source : List (Copy N c))
    (cap : Nat) (fits : source.length≤cap) :
    rootWork whereAt source≤source.length*(12*Accounting.bits (2*cap)+8) := by
  have each (group : BodyRootVolume.Run (Copy N c)) (mem : group∈(byRoot whereAt source).1) :=
    group_bound whereAt group cap ((NativeMemorySparseBounds.group_length whereAt source group mem).trans fits)
  have sum := NativeGraftTreeVolume.sum_bound (byRoot whereAt source).1
    (groupWork whereAt) (fun group => group.members.length) (12*Accounting.bits (2*cap)+8)
    (fun group mem => (each group mem).trans_eq (Nat.mul_comm ..))
  have total : (((byRoot whereAt source).1).map (fun group => group.members.length)).sum=source.length := by
    rw [←List.length_flatMap]
    simp only [byRoot,BodyRootVolume.runs_flatten,SSSP.OrderedGrouping.Costs.sort_correct,List.length_mergeSort]
  rw [total,Nat.mul_comm] at sum
  exact sum

def bankWork (data : Table N b) (whereAt : Copy N c → Location trees) (source : List (Copy N c)) : Nat :=
  ((List.finRange b).map (fun body => rootWork whereAt ((byBody data source).get body))).sum

theorem bank_bound (data : Table N b) (whereAt : Copy N c → Location trees) (source : List (Copy N c))
    (cap : Nat) (fits : ∀body,((byBody data source).get body).length≤cap) :
    bankWork data whereAt source≤source.length*(12*Accounting.bits (2*cap)+8) := by
  have each (body : Fin b) := roots_bound whereAt ((byBody data source).get body) cap (fits body)
  have sum := NativeGraftTreeVolume.sum_bound (List.finRange b)
    (fun body => rootWork whereAt ((byBody data source).get body))
    (fun body => ((byBody data source).get body).length) (12*Accounting.bits (2*cap)+8)
    (fun body _ => (each body).trans_eq (Nat.mul_comm ..))
  exact sum.trans ((Nat.mul_le_mul_left _ (NativeBucketVolume.bucket_mass _ source)).trans_eq (Nat.mul_comm ..))

variable (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε)
local notation "D" => NativeMemoryGraft.run q limit ε eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)

theorem actual (δ : ℝ) :
    bankWork T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)≤
      62720*(q.addresses.size*Accounting.L q.addresses.size) := by
  have bound := bank_bound T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)
    (448*Accounting.blockSize q.addresses.size)
    (fun body => (NativeMemoryBodyVolume.actual_body_population q limit ε eps body).le)
  have count := NativeMemoryVolume.actual_roster q limit ε eps P
  have bits : Accounting.bits (2*(448*Accounting.blockSize q.addresses.size))≤Accounting.L q.addresses.size+10 := by
    have h := SSSP.OrderedGrouping.Costs.multiplicity_bits q.addresses.size 896
    exact (LocalCosts.bits_mono (show 2*(448*Accounting.blockSize q.addresses.size)≤
      2+896*Accounting.blockSize q.addresses.size by omega)).trans (by simpa [Accounting.bits] using h)
  have positive : 1≤Accounting.L q.addresses.size := Accounting.iter_pos 4 q.addresses.size
  have factor : 12*Accounting.bits (2*(448*Accounting.blockSize q.addresses.size))+8≤140*Accounting.L q.addresses.size := by omega
  exact bound.trans ((Nat.mul_le_mul count factor).trans_eq (by ring))

end UndirectedSSSP.NativeMemorySparseSetup
