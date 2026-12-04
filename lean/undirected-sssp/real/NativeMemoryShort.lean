import NativeMemoryContainers

/-! The concrete old working fee of a registered short same-body edge
fits the selected nonreset bottom. Its occupied final endpoints
therefore share a physical container or pass at zero. Reverse active and
forward passive memory selection use the same advancing-band calculation. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryShort
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeOldRegistration (test)
open NativeMemoryRegistration (raw micro)
open NativeMemoryCopies (read tracks)
open NativeMemoryTargets (direction budget)
open NativeBodyMemory (radius native choices)
open OrderedCuts (Hierarchy Location)
open MemoryBands (Band advance)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard

theorem monotone {trees : Nat→NativeCappedForest.ClockTree} {α β : ℝ} (ha : 0≤α) (le : α≤β)
    (x y : Location trees) (saved : test α x y=true) : test β x y=true := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases same : i=j
  · subst j
    simp only [test] at saved ⊢
    exact (NativeOldRegistration.localTest_barrier (ha.trans le) ..).mpr (((NativeOldRegistration.localTest_barrier ha ..).mp saved).trans le)
  · simp only [test,dite_eq_right same] at saved ⊢
    exact saved

theorem owner_soft (v : Fin q.addresses.size) (j : Fin (geometry q p).bodyCount) (owned : (G).owner.get v=some j) :
    ((T).get v).hard=false := by
  apply Bool.eq_false_iff.mpr
  intro hard
  have zero := NativeDelays.hard_radius_zero G v hard
  have positive := NativeMemoryRegistration.soft q p v j owned
  simp only [NativeRoles.table_read] at zero
  change 0<((G).stage.radii.label v:ℝ) at positive
  simp [zero] at positive

theorem work (r : NativeMemoryOperating.currentRow q D) (δ : ℝ) (j : Fin (geometry q p).bodyCount)
    (a : (G).owner.get r.tail.site=some j) (z : (G).owner.get r.head.site=some j) :
    (NativeDelays.operation δ p.guard T r.op).work=δ*(((E).get r.op.id).weight+radius G r.tail.site+radius G r.head.site) := by
  have left := owner_soft q p _ _ a
  have right := owner_soft q p _ _ z
  have oa : ((T).get r.tail.site).body=some j := by simpa only [NativeRoles.table_read] using a
  have oz : ((T).get r.head.site).body=some j := by simpa only [NativeRoles.table_read] using z
  have interior : NativeDelays.interior ((T).get r.tail.site) ((T).get r.head.site)=true := by
    simp [NativeDelays.interior,NativeDelays.sameBody,left,right,oa,oz]
  change (NativeDelays.row δ p.guard _ _ ((T).get r.tail.site) ((T).get r.head.site) _).work=_
  rw [NativeDelays.row,ite_eq_left interior]
  simp only [NNReal.coe_add,NativeRoles.table_read,radius]
  ring

theorem receipt (a : Handle q D) (b : Band ℝ) (memory : read M a=some (some b)) :
    some b∈choices M a.site := List.mem_of_getElem? memory

theorem amount (a : Handle q D) (ε : ℝ) (b : Band ℝ) (memory : read M a=some (some b))
    (normal : a.role.role≠.late) : budget M ε a=ε*b.bottom := by
  simp [budget,normal,NativeMemoryCopies.bottom,memory]

theorem pass (δ ε : ℝ) (dp : 0≤δ) (gap : 12*δ≤ε) (guard : 1≤p.guard) (shape : ∀i,Hierarchy (D.trees i))
    (source : Fin (capacity q D)) (r : NativeMemoryOperating.currentRow q D)
    (stored : r∈NativeCopiedRows.register ops (raw q p D δ ε source).placement (raw q p D δ ε source).permits)
    (front : Bool) (left : direction r.tail.role.role=some front) (right : direction r.head.role.role=some front)
    (noH₁ : r.tail.role.role≠.late) (noH₂ : r.head.role.role≠.late)
    (j : Fin (geometry q p).bodyCount)
    (oa : (G).owner.get r.tail.site=some j) (oz : (G).owner.get r.head.site=some j)
    (short : (((E).get r.op.id).weight:ℝ)≤4*max (radius G r.tail.site) (radius G r.head.site))
    (past next : Band ℝ)
    (nativeRead : native M (if front then r.tail.site else r.head.site)=some next)
    (oldRead : read M (if front then r.head else r.tail)=some (some past))
    (newRead : read M (if front then r.tail else r.head)=some (some (advance past next false)))
    (nonreset : next.index<past.index → next.index+1≥past.index ∧ past.segment=next.segment) :
    ((NativeMemoryJobs.start q p D δ r.tail).tree=(NativeMemoryJobs.start q p D δ r.head).tree ∧
      NativeMemoryJobs.scope q p D δ ε r.tail=NativeMemoryJobs.scope q p D δ ε r.head) ∨
      test 0 (NativeMemoryJobs.clock q p D δ ε (micro q) r.tail) (NativeMemoryJobs.clock q p D δ ε (micro q) r.head)=true := by
  obtain ⟨id,onA,onZ,_,_⟩ := (NativeCopiedRows.register_exact ..).mp stored
  have roles := NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx id)
  have a := (NativeMemoryJobs.roster_exact q p D r.tail).mpr ⟨roles.1,onA⟩
  have z := (NativeMemoryJobs.roster_exact q p D r.head).mpr ⟨roles.2.1,onZ⟩
  have ep : 0≤ε := by linarith
  have paid := NativeMemoryOperating.first q p D δ ε dp guard shape source r stored
  rw [work q p D r δ j oa oz] at paid
  have w₀ : 0≤(((E).get r.op.id).weight:ℝ) := NNReal.coe_nonneg _
  have a₀ : 0≤radius G r.tail.site := NNReal.coe_nonneg _
  have z₀ : 0≤radius G r.head.site := NNReal.coe_nonneg _
  have nn := mul_nonneg dp ((add_nonneg (add_nonneg w₀ a₀) z₀))
  apply NativeMemoryContainers.pass q p D δ ε ep j _ _ a z (by simpa only [NativeRoles.table_read] using oa)
    (by simpa only [NativeRoles.table_read] using oz) front left right
  all_goals cases front
  all_goals simp only [ite_true,Bool.false_eq_true,ite_false] at nativeRead oldRead newRead ⊢
  · have chosen := NativeMemoryOrder.short_nondecrease G (NativeMemoryRegistration.soft q p) oa oz (receipt q p D _ _ oldRead) nativeRead nonreset
    rw [amount q p D _ _ _ oldRead noH₁,amount q p D _ _ _ newRead noH₂]
    exact mul_le_mul_of_nonneg_left chosen ep
  · have chosen := NativeMemoryOrder.short_nondecrease G (NativeMemoryRegistration.soft q p) oz oa (receipt q p D _ _ oldRead) nativeRead nonreset
    rw [amount q p D _ _ _ oldRead noH₂,amount q p D _ _ _ newRead noH₁]
    exact mul_le_mul_of_nonneg_left chosen ep
  · have bill := NativeMemoryOrder.short_nondecrease_paid G (NativeMemoryRegistration.soft q p) oa oz (receipt q p D _ _ oldRead) nativeRead nonreset short dp gap le_rfl
    rw [amount q p D _ _ _ newRead noH₂]
    exact monotone nn bill.2 _ _ paid
  · rw [max_comm] at short
    have bill := NativeMemoryOrder.short_nondecrease_paid G (NativeMemoryRegistration.soft q p) oz oa (receipt q p D _ _ oldRead) nativeRead nonreset short dp gap le_rfl
    rw [amount q p D _ _ _ newRead noH₁]
    apply monotone nn _ _ _ paid
    exact (by linarith only [bill.2])

end UndirectedSSSP.NativeMemoryShort
