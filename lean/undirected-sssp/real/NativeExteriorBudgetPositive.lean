import NativeBaseEntryFunding

/-! A genuine nonloop row makes the paper's common edge floor positive;
in particular every soft donor has positive early-envelope slack. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorBudgetPositive
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical

private theorem least (xs : List ℝ≥0) (a : ℝ≥0) (pos : 0<a) (each : ∀x∈xs,0<x) : 0<xs.foldl min a := by
  induction xs generalizing a with
  | nil => exact pos
  | cons x xs ih => exact ih _ (lt_min pos (each x List.mem_cons_self)) (fun z hz => each z (List.mem_cons_of_mem _ hz))

theorem weight (op : NativeRoles.Operation E) (apart : op.tail.site≠op.head.site) : 0<HardBudgets.leastWeight 0 E := by
  have nonloop : ((E).get op.id).left≠((E).get op.id).right := by
    obtain ⟨edge,at_,_,ends⟩ := op.original
    obtain rfl := Option.some.inj at_
    rcases ends with ⟨left,right⟩|⟨left,right⟩ <;> intro same <;> apply apart <;> grind
  have member : ((E).get op.id).weight∈HardBudgets.weights E := List.mem_map.mpr
    ⟨op.id,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true nonloop⟩,rfl⟩
  have pos (w) (hw : w∈HardBudgets.weights E) : 0<w := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  unfold HardBudgets.leastWeight
  cases eq : HardBudgets.weights E with
  | nil => rw [eq] at member;cases member
  | cons x xs =>
    apply least xs x (pos _ (eq ▸ List.mem_cons_self))
    exact fun y hy => pos _ (eq ▸ List.mem_cons_of_mem _ hy)

theorem budget (op : NativeRoles.Operation E) (apart : op.tail.site≠op.head.site) (v : Fin N) : 0<(G).budget.get v := by
  let floor := (P).floor (HardBudgets.leastWeight 0 E)
  have positive : 0<floor := div_pos (weight q op apart) (by norm_num)
  let marks := (G).stage.marking
  let rows := HardBudgets.collect (G).stage.old.label marks.hard marks.guards
  let initial := Vector.replicate N floor
  have le := ((HardBudgets.merge_le_iff rows initial v (G).budget[v]).mp (le_refl _)).1
  have initialValue : initial.get v=floor := Vector.getElem_replicate v.isLt
  rw [initialValue] at le
  exact positive.trans_le le

theorem beta (op : NativeRoles.Operation E) (apart : op.tail.site≠op.head.site) (v : Fin N)
    (j : Fin (G).bodyCount) (owned : (G).owner.get v=some j) : 0<((T).get v).envelope.beta :=
  (show 0<NativeBaseEntryFunding.grant q P v by exact_mod_cast budget q op apart v).trans_le
    ((NativeBaseEntryFunding.envelope q v j owned).trans (NativeBaseHigh.paper_caps q v j owned).passive)

end UndirectedSSSP.NativeExteriorBudgetPositive
