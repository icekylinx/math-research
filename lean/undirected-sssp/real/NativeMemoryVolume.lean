import NativeMemoryCapacity

/-! Actual address, ticket and copied-writer volumes. The global maximum
fiber capacity is a proved constant for the constructed memory forest, so
the existing finite registration loops allocate linear-sized tables. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address Table)
open NativeCopiedRows (Copy Placement Registered)
open NativeMarkedFiberJobs (Anchors slots size marks)

variable {n m N b c : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n}
  {mask : SourceMask es s} {trees : Nat → MarkTree.Tree ℝ}

theorem flat_bound {X Y : Type*} (xs : List X) (f : X → List Y) (cap : Nat)
    (bound : ∀x∈xs,(f x).length≤cap) : (xs.flatMap f).length≤xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have first := bound x (by simp)
    have rest := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem old_roster (data : Table N b) (count : Nat) (A : Anchors N trees) :
    (NativeMemoryTargets.oldCopies data count A).length≤7*N*slots count A := by
  unfold NativeMemoryTargets.oldCopies
  refine (flat_bound _ _ (slots count A) ?_).trans ?_
  · intro a _
    simpa only [List.length_map,List.length_finRange] using
      NativeOldFibers.capacity_bound count (marks A) (NativeOldRegistration.base a)
  · exact Nat.mul_le_mul_right _ (NativeRoles.tickets_size data)

theorem tickets (data : Table N b) (layout : Placement N c) :
    (NativeCopiedRows.roster data layout).length≤7*N*c := by
  unfold NativeCopiedRows.roster
  apply (List.length_filter_le ..).trans
  exact (flat_bound _ _ c (by simp)).trans (Nat.mul_le_mul_right _ (NativeRoles.tickets_size data))

theorem registered {edges : NativeRoles.Edges N m} (data : Table N b) (factor : ℝ≥0)
    (layout : Placement N c) (permits : Registered edges c → Bool) :
    (NativeCopiedRows.register (NativeRoles.operations edges data factor) layout permits).length≤64*m*c*c*c :=
  (NativeCopiedRows.register_count ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (NativeRoles.operations_size data factor))))

theorem compiled_batches {edges : NativeRoles.Edges N m} (data : Table N b) (factor : ℝ≥0)
    (layout : Placement N c) (permits : Registered edges c → Bool) :
    (NativeCopiedRows.compiled data factor layout permits).batches.length≤64*m*c*c*c+N*c*c := by
  unfold NativeCopiedRows.compiled
  dsimp only
  rw [List.length_append]
  apply Nat.add_le_add
  · exact (List.length_filterMap_le ..).trans (registered data factor layout permits)
  · refine (flat_bound _ _ (c*c) ?_).trans ?_
    · intro w _
      refine (flat_bound _ _ c ?_).trans_eq ?_
      · intro i _
        exact (List.length_filterMap_le ..).trans_eq List.length_finRange
      · rw [List.length_finRange]
    · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (c*c) (NativeRoles.wakes_size data)

variable (q : mask.Quotient) (limit : Nat) (ε : ℝ≥0) (eps : 0<ε)
local notation "D" => NativeMemoryGraft.run q limit ε eps
local notation "C" => 2*NativeMemoryJobs.capacity q D

theorem dense_addresses : 8*q.addresses.size*C≤512*q.addresses.size := by
  have cap := NativeMemoryCapacity.doubled_capacity q limit ε eps
  exact (Nat.mul_le_mul_left (8*q.addresses.size) cap).trans_eq (by ring)

theorem actual_roster (p : NativeGroupedSolve.Parameters) :
    (NativeMemoryJobs.roster q p D).length≤448*q.addresses.size := by
  have used := NativeMemoryTargets.copies_bound (NativeBodyMemory.fromGeometry (NativeGroupedSolve.geometry q p))
    (NativeMemoryTargets.oldCopies (NativeRoles.table (NativeGroupedSolve.geometry q p)) (D).count (D).names)
  have old := old_roster (NativeRoles.table (NativeGroupedSolve.geometry q p)) (D).count (D).names
  have cap := NativeMemoryCapacity.run_capacity q limit ε eps
  have small := Nat.mul_le_mul_left (7*q.addresses.size) cap
  change (NativeMemoryJobs.roster q p D).length≤_ at used
  calc
    _ ≤ 2*(7*q.addresses.size*NativeMemoryJobs.capacity q D) := used.trans (Nat.mul_le_mul_left 2 old)
    _ ≤ 2*(7*q.addresses.size*32) := Nat.mul_le_mul_left 2 small
    _ = _ := by ring

theorem actual_tickets (data : Table q.addresses.size b) (layout : Placement q.addresses.size C) :
    (NativeCopiedRows.roster data layout).length≤448*q.addresses.size := by
  have cap := NativeMemoryCapacity.doubled_capacity q limit ε eps
  exact (tickets data layout).trans ((Nat.mul_le_mul_left (7*q.addresses.size) cap).trans_eq (by ring))

theorem actual_registered {edges : NativeRoles.Edges q.addresses.size m}
    (data : Table q.addresses.size b) (factor : ℝ≥0) (layout : Placement q.addresses.size C)
    (permits : Registered edges C → Bool) :
    (NativeCopiedRows.register (NativeRoles.operations edges data factor) layout permits).length≤16777216*m := by
  have cap := NativeMemoryCapacity.doubled_capacity q limit ε eps
  have growth := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (64*m) cap) cap) cap
  exact (registered data factor layout permits).trans (growth.trans_eq (by ring))

theorem actual_batches {edges : NativeRoles.Edges q.addresses.size m}
    (data : Table q.addresses.size b) (factor : ℝ≥0) (layout : Placement q.addresses.size C)
    (permits : Registered edges C → Bool) :
    (NativeCopiedRows.compiled data factor layout permits).batches.length≤16777216*m+4096*q.addresses.size := by
  have cap := NativeMemoryCapacity.doubled_capacity q limit ε eps
  have rows := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (64*m) cap) cap) cap
  have wakes := Nat.mul_le_mul (Nat.mul_le_mul_left q.addresses.size cap) cap
  exact (compiled_batches data factor layout permits).trans ((Nat.add_le_add rows wakes).trans_eq (by ring))

end UndirectedSSSP.NativeMemoryVolume
