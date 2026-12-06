import NativeCopiedRows

/-! The actual compiled writer inventory has one row per batch.
Its size counts every physical copy and host wake, without deduplicating
requests. This is an inventory bound, not a bound on repeated bucket checks. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeCopiedWriterVolume
open scoped NNReal
open NativeRoles (Table)
open NativeCopiedRows (Copy Placement Registered register compiled)
open PhysicalBusiness (Batch)
variable {n m b c : Nat} {edges : NativeRoles.Edges n m}

private theorem flat_length {A B : Type*} (xs : List A) (f : A→List B) (k : Nat)
    (bound : ∀x∈xs,(f x).length≤k) : (xs.flatMap f).length≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bound x (List.mem_cons_self ..)
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem batches (cache : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c→Bool) :
    (compiled cache factor layout permits).batches.length≤64*m*c*c*c+n*c*c := by
  have first : (compiled cache factor layout permits).batches.length≤
      (NativeRoles.operations edges cache factor).length*c*c*c+
        (NativeRoles.wakes cache).length*(c*c) := by
    change List.length (α := Batch (OriginalRows.graph edges) (@Copy.site n c)) (_++_)≤_
    rw [List.length_append]
    apply Nat.add_le_add
    · exact (List.length_filterMap_le _ _).trans (NativeCopiedRows.register_count _ _ _)
    · apply flat_length
      intro w hw
      refine (flat_length (List.finRange c) _ c ?_).trans_eq ?_
      · intro i hi
        exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
      · simp only [List.length_finRange]
  have rows := Nat.mul_le_mul_right c (Nat.mul_le_mul_right c
    (Nat.mul_le_mul_right c (NativeRoles.operations_size (edges:=edges) cache factor)))
  have wakes := Nat.mul_le_mul_right (c*c) (NativeRoles.wakes_size cache)
  exact first.trans ((Nat.add_le_add rows wakes).trans_eq (by ring))

theorem singleton (cache : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c→Bool)
    (batch : Batch (OriginalRows.graph edges) (@Copy.site n c))
    (inside : batch∈(compiled cache factor layout permits).batches) : batch.rows.length=1 := by
  change batch∈_++_ at inside
  rcases List.mem_append.mp inside with ordinary|wake
  · obtain ⟨r,stored,built⟩ := List.mem_filterMap.mp ordinary
    unfold Registered.batch at built
    cases kind : r.op.dispatch <;> simp only [kind] at built
    · contradiction
    all_goals
      split at built
      · cases Option.some.inj built
        rfl
      · contradiction
  · obtain ⟨w,hw,rest⟩ := List.mem_flatMap.mp wake
    obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨j,hj,built⟩ := List.mem_filterMap.mp rest
    change (if layout.live (⟨⟨w.host,.hard⟩,i⟩ : Copy n c) &&
        layout.live (⟨⟨w.guest,.late⟩,j⟩ : Copy n c) then
      some ⟨(⟨⟨w.host,.hard⟩,i⟩ : Copy n c),
        .direct (⟨⟨w.host,.hard⟩,i⟩ : Copy n c).index.val,
        [.hostWake (NativeCopiedRows.fire cache layout ⟨⟨w.guest,.late⟩,j⟩) w.beta]⟩
      else none)=some batch at built
    split at built
    · cases Option.some.inj built
      rfl
    · contradiction

theorem rows (cache : Table n b) (factor : ℝ≥0) (layout : Placement n c)
    (permits : Registered edges c→Bool) :
    ((compiled cache factor layout permits).batches.map (fun batch => batch.rows.length)).sum=
      (compiled cache factor layout permits).batches.length := by
  have count (xs : List (Batch (OriginalRows.graph edges) (@Copy.site n c)))
      (one : ∀x∈xs,x.rows.length=1) : (xs.map (fun batch => batch.rows.length)).sum=xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have tail := ih (fun y hy => one y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,one x (List.mem_cons_self ..),tail]
      omega
  exact count _ (singleton cache factor layout permits)

end UndirectedSSSP.NativeCopiedWriterVolume
