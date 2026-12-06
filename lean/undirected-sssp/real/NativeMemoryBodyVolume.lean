import NativeBucketVolume
import NativeBodyBoards

/-! Per-body population and the measured root-group sorts of the actual
memory plan. The logarithm is that of the paper's body size, even though
root numbers themselves belong to the full forest. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryBodyVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address Table)
open NativeCopiedRows (Copy)
open NativeMarkedFiberJobs (Anchors slots marks)
open NativeMemoryTargets (oldCopies copies byBody byRoot)
open NativeBucketVolume (filtered_expansion bucket_mass)

variable {n m N b c : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n}
  {mask : SourceMask es s} {trees : Nat → MarkTree.Tree ℝ}

theorem old_filtered (data : Table N b) (count : Nat) (A : Anchors N trees) (test : Address N → Bool) :
    ((oldCopies data count A).filter (fun a => test a.role)).length≤
      ((NativeRoles.tickets data).filter test).length*slots count A := by
  unfold oldCopies
  apply filtered_expansion
  · intro a _
    simpa only [List.length_map,List.length_finRange] using
      NativeOldFibers.capacity_bound count (marks A) (NativeOldRegistration.base a)
  · intro a _ y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rfl

theorem copied_filtered (memory : NativeBodyMemory.Table N ℝ) (old : List (Copy N c))
    (test : Address N → Bool) :
    ((copies memory old).filter (fun a => test a.role)).length≤
      (old.filter (fun a => test a.role)).length*2 := by
  unfold copies
  apply filtered_expansion
  · intro a _
    exact (List.length_filter_le ..).trans_eq (by simp)
  · intro a _ y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    rfl

theorem body_population (data : Table N b) (memory : NativeBodyMemory.Table N ℝ)
    (count : Nat) (A : Anchors N trees) (body : Fin b) :
    ((byBody data (copies memory (oldCopies data count A))).get body).length≤
      ((NativeBodyBoards.roster data).get body).length*slots count A*2 := by
  rw [byBody,BusinessIndex.bucketed_at,NativeBodyBoards.roster_at]
  exact (copied_filtered memory (oldCopies data count A) (NativeBodyBoards.bodyTickets data body)).trans
    (Nat.mul_le_mul_right 2 (old_filtered data count A (NativeBodyBoards.bodyTickets data body)))

def rootTests (data : Table N b) (whereAt : Copy N c → OrderedCuts.Location trees) (xs : List (Copy N c)) : Nat :=
  ((List.finRange b).map (fun body => (byRoot whereAt ((byBody data xs).get body)).2)).sum

theorem root_tests_bound (data : Table N b) (whereAt : Copy N c → OrderedCuts.Location trees)
    (xs : List (Copy N c)) (cap : Nat) (bound : ∀body,((byBody data xs).get body).length≤cap) :
    rootTests data whereAt xs≤xs.length*Accounting.bits cap := by
  let depth := Accounting.bits cap
  have each (body : Fin b) : (byRoot whereAt ((byBody data xs).get body)).2≤
      ((byBody data xs).get body).length*depth :=
    NativeMemoryTargets.byRoot_tests _ _ depth ((bound body).trans Nat.lt_log2_self.le)
  have sum (bodies : List (Fin b)) :
      (bodies.map (fun i => (byRoot whereAt ((byBody data xs).get i)).2)).sum≤
        (bodies.map (fun i => ((byBody data xs).get i).length)).sum*depth := by
    induction bodies with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (each a) ih
  exact (sum (List.finRange b)).trans (Nat.mul_le_mul_right depth (bucket_mass _ xs))

variable (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε)
local notation "D" => NativeMemoryGraft.run q limit ε eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G

theorem actual_body_population (body : Fin (G).bodyCount) :
    ((byBody T (NativeMemoryJobs.roster q P D)).get body).length<448*Accounting.blockSize q.addresses.size := by
  have used := body_population T (NativeBodyMemory.fromGeometry G) (D).count (D).names body
  have roles := NativeBodyBoards.geometry_roster_size (NativeGroupedSolve.prepared q P)
    (NativeGroupedSolve.positive q) (P).blockPositive (P).half (P).halfPositive
    (P).candidate (P).comparable (P).guard (P).floor body
  have cap := NativeMemoryCapacity.run_capacity q limit ε eps
  have bound := Nat.mul_le_mul_right 2
    (Nat.mul_le_mul_left (((NativeBodyBoards.roster T).get body).length) cap)
  change ((byBody T (NativeMemoryJobs.roster q P D)).get body).length≤_ at used
  have strict := Nat.mul_lt_mul_of_pos_right roles (by decide : 0<64)
  have width := NativeRadialCompiler.half_block q.addresses.size
  change 2*(P).half=Accounting.blockSize q.addresses.size at width
  calc
    _ ≤ ((NativeBodyBoards.roster T).get body).length*32*2 := used.trans bound
    _ < (14*(P).half)*64 := by
      simpa only [NativeGroupedSolve.geometry,Nat.mul_assoc,show 32*2=64 from rfl] using strict
    _ = 448*(2*(P).half) := by ring
    _ = _ := by rw [width]

theorem actual_root_tests (δ : ℝ) :
    rootTests T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)≤
      4480*(q.addresses.size*Accounting.L q.addresses.size) := by
  have first := root_tests_bound T (NativeMemoryJobs.start q P D δ) (NativeMemoryJobs.roster q P D)
    (448*Accounting.blockSize q.addresses.size) (fun body => (actual_body_population q limit ε eps body).le)
  have count := NativeMemoryVolume.actual_roster q limit ε eps P
  have bits : Accounting.bits (448*Accounting.blockSize q.addresses.size)≤Accounting.L q.addresses.size+9 := by
    have h := SSSP.OrderedGrouping.Costs.multiplicity_bits q.addresses.size 448
    have mono := LocalCosts.bits_mono (show 448*Accounting.blockSize q.addresses.size≤
      2+448*Accounting.blockSize q.addresses.size by omega)
    exact mono.trans (by simpa [Accounting.bits] using h)
  have logPositive : 1≤Accounting.L q.addresses.size := Accounting.iter_pos 4 _
  have logBound : Accounting.L q.addresses.size+9≤10*Accounting.L q.addresses.size := by omega
  exact first.trans ((Nat.mul_le_mul count (bits.trans logBound)).trans_eq (by ring))

end UndirectedSSSP.NativeMemoryBodyVolume
