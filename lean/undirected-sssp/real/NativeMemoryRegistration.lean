import NativeMemoryJobs

/-! The two-placement job book contains every generated passive and
reverse active memory transition of a selected old row. The packet
unit is computed from the actual positive input quotient. The final
H's maximum compatible memory satisfies the same radius bound as an
individually selected lane. -/

noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryRegistration
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest capacity Handle)
open NativeCopiedRows (Copy Registered)
open NativeBodyMemory (fromGeometry choices radius)
open NativeMemoryCopies (read tracks drop)
open MemoryBands (Band)
variable {n m k : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical

private def floorOf (xs : List ℝ) : ℝ := xs.foldr min 1

private theorem floor_pos (xs : List ℝ) (positive : ∀ x∈xs,0<x) : 0<floorOf xs := by
  induction xs with
  | nil => exact zero_lt_one
  | cons x xs ih => exact lt_min (positive x List.mem_cons_self) (ih fun y hy => positive y (List.mem_cons_of_mem _ hy))

private theorem floor_le {x : ℝ} {xs : List ℝ} (member : x∈xs) : floorOf xs≤x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact min_le_left ..
    · exact (min_le_right ..).trans (ih tail)

def weights := (List.finRange q.packed.size).map fun i => ((E).get i).weight.val
def micro := floorOf (weights q)/32

theorem micro_positive : 0<micro q := by
  apply div_pos _ (by norm_num)
  apply floor_pos
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact_mod_cast (show 0<((E).get i).weight from (HardeningPipeline.edges_get q.numerical i) ▸ NativeGroupedSolve.positive q i)

theorem micro_below (i : Fin q.packed.size) : micro q<((E).get i).weight.val/16 := by
  have lower := floor_le (List.mem_map_of_mem (f := fun j => ((E).get j).weight.val) (List.mem_finRange i))
  have positive := micro_positive q
  change 0<floorOf (weights q)/32 at positive
  change floorOf (weights q)≤_ at lower
  unfold micro
  linarith

theorem soft (x : Fin q.addresses.size) (j : Fin (geometry q p).bodyCount) (owned : (G).owner.get x=some j) :
    0<radius G x := NativeBodyMemory.fromGeometry_positive _ _ _ _ _ _ _ _ _ x j owned

private theorem fold_max {R : ℝ} (xs : List (Band ℝ)) (h : ℝ) (hh : 0≤h ∧ h≤R)
    (bound : ∀ b∈xs,b.bottom≤R) :
    0≤xs.foldl (fun h b => max h b.bottom) h ∧ xs.foldl (fun h b => max h b.bottom) h≤R := by
  induction xs generalizing h with
  | nil => exact hh
  | cons b xs ih =>
    exact ih _ ⟨hh.1.trans (le_max_left ..),max_le hh.2 (bound b List.mem_cons_self)⟩
      (fun b hb => bound b (List.mem_cons_of_mem _ hb))

theorem largest (v : Fin q.addresses.size) :
    0≤NativeMemoryTargets.largest M v ∧ NativeMemoryTargets.largest M v≤2*radius G v := by
  have pos : 0≤radius G v := NNReal.coe_nonneg _
  apply fold_max _ 0 ⟨le_rfl,by linarith⟩
  intro b hb
  obtain ⟨item,allowed,equal⟩ := List.mem_filterMap.mp hb
  have found : item=some b := equal
  have shape := (NativeMemoryOrder.available_window G (soft q p) v (found ▸ allowed)).2.1
  linarith

theorem allowance (ε : ℝ) (ep : 0≤ε) (a : Handle q D) :
    0≤NativeMemoryTargets.budget M ε a ∧ NativeMemoryTargets.budget M ε a≤2*ε*radius G a.site := by
  unfold NativeMemoryTargets.budget
  split
  · obtain ⟨nn,cap⟩ := largest q p a.site
    exact ⟨mul_nonneg ep nn,(mul_le_mul_of_nonneg_left cap ep).trans_eq (by ring)⟩
  · have rpos : 0≤radius G a.site := NNReal.coe_nonneg _
    have zero : 0≤2*ε*radius G a.site := by positivity
    unfold NativeMemoryCopies.bottom
    cases atBand : read M a with
    | none => simp [zero]
    | some band =>
      cases band with
      | none => simp [zero]
      | some b =>
        have listed : some b∈choices M a.site := List.mem_of_getElem? atBand
        simpa using NativeMemoryOrder.affordable_bounds G (soft q p) a.site listed ep

abbrev prior (δ : ℝ) (sourceSlot : Fin (capacity q D)) :=
  NativeRegularFiberExecution.program q p D.names D.count D.fallback (fun _ => 0) (fun _ => 0) D.positive δ sourceSlot
abbrev raw (δ ε : ℝ) (sourceSlot : Fin (capacity q D)) :=
  NativeMemoryJobs.raw q p D δ ε (micro q) (micro_positive q) sourceSlot
abbrev oldRow := Registered (HardeningPipeline.edges q.numerical) (capacity q D)
local notation "ops" => NativeRoles.operations E T p.guard

/-- Every paper memory transition is installed, including both
directions of band selection and an independent once-only ready launch.
The registration test reads the final program's true row book. -/
theorem installed (δ ε : ℝ) (sourceSlot : Fin (capacity q D)) (r : oldRow q D)
    (selected : r∈NativeCopiedRows.register ops (prior q p D δ sourceSlot).placement (prior q p D δ sourceSlot).permits)
    (variant : NativeBodyMemory.Variant r.op)
    (generated : variant∈NativeBodyMemory.operationVariants G M r.op) (launch : Fin 2) :
    ∃ i j k : Fin 2, let placed := NativeMemoryCopies.row r i j k
      placed∈NativeCopiedRows.register ops (raw q p D δ ε sourceSlot).placement (raw q p D δ ε sourceSlot).permits ∧
      (tracks r.op.tail.role=true → read M placed.tail=some variant.band.tail) ∧
      (tracks r.op.head.role=true → read M placed.head=some variant.band.head) ∧
      (tracks r.op.tail.role=false → i=0) ∧ (tracks r.op.head.role=false → j=0) := by
  let older := prior q p D δ sourceSlot
  let F := NativeMemoryJobs.firstFibers q p D δ
  let scope := NativeMemoryJobs.scope q p D δ ε
  obtain ⟨i,j,retained,tail,head,untrackedTail,untrackedHead⟩ := NativeMemoryCopies.compiled G F older.placement scope δ
    p.guard r selected (soft q p) variant generated launch
  refine ⟨i,j,_,?_,tail,head,untrackedTail,untrackedHead⟩
  have identical : (raw q p D δ ε sourceSlot).permits=NativeOldRegistration.permits (NativeMemoryCopies.fibers F) δ p.guard T :=
    funext (NativeMemoryJobs.registered_price q p D δ ε (micro q) (micro_positive q) sourceSlot)
  rw [identical]
  exact retained

end UndirectedSSSP.NativeMemoryRegistration
