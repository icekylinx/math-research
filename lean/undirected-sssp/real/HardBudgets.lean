import HardMarks

/-! Compute the maximum grant for each soft vertex in one pass. The common
floor can be evaluated by a fixed scaling operation on the least edge price. -/

namespace UndirectedSSSP.HardBudgets

open scoped NNReal
open HardMarks (Guard)

variable {n m : Nat}

def collect {D : Type*} [LinearOrder D] (prices : Fin n → D) (hard : Vector Bool n)
    (links : List (Guard n)) : List (Fin n × D) :=
  links.filterMap fun g =>
    if hard.get g.low || hard.get g.high then none else some (g.high,prices g.pivot)

theorem collect_mem {D : Type*} [LinearOrder D] (prices : Fin n → D) (hard : Vector Bool n)
    (links : List (Guard n)) (v : Fin n) (p : D) :
    (v,p) ∈ collect prices hard links ↔ ∃ g ∈ links, g.high = v ∧ prices g.pivot = p ∧
      hard.get g.low = false ∧ hard.get g.high = false := by
  unfold collect
  rw [List.mem_filterMap]
  apply exists_congr
  intro g
  cases hl : hard.get g.low <;> cases hh : hard.get g.high <;> simp_all

def merge {D : Type*} [LinearOrder D] (grants : List (Fin n × D))
    (initial : Vector D n) : Vector D n :=
  grants.foldl (fun budget (v,p) =>
    budget.set v.val (max p (budget.get v)) v.isLt) initial

def weights {D : Type*} (es : OriginalRows.Input n m D) : List D :=
  ((List.finRange m).filter fun i => decide ((es.get i).left ≠ (es.get i).right)).map
    fun i => (es.get i).weight

def leastWeight {D : Type*} [LinearOrder D] (zero : D) (es : OriginalRows.Input n m D) : D :=
  match weights es with
  | [] => zero
  | w::ws => ws.foldl min w

theorem merge_le_iff {D : Type*} [LinearOrder D] (grants : List (Fin n × D))
    (initial : Vector D n) (v : Fin n) (value : D) :
    (merge grants initial).get v ≤ value ↔ initial.get v ≤ value ∧
      ∀ p, (v,p) ∈ grants → p ≤ value := by
  induction grants generalizing initial with
  | nil => simp [merge]
  | cons g gs ih =>
    obtain ⟨x,p⟩ := g
    unfold merge
    rw [List.foldl_cons]
    let next := initial.set x.val (max p (initial.get x)) x.isLt
    change (merge gs next).get v ≤ value ↔ _
    rw [ih]
    by_cases eq : x = v
    · subst x
      have exact : next.get v = max p (initial.get v) := Vector.getElem_set_self v.isLt
      rw [exact, max_le_iff]
      constructor
      · rintro ⟨⟨first,start⟩,rest⟩
        refine ⟨start,fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with eq | later
        · rw [show z = p from congrArg Prod.snd eq]
          exact first
        · exact rest z later
      · rintro ⟨start,all⟩
        exact ⟨⟨all p List.mem_cons_self,start⟩,
          fun z hz => all z (List.mem_cons_of_mem _ hz)⟩
    · have diff : x.val ≠ v.val := fun e => eq (Fin.ext e)
      have exact : next.get v = initial.get v := Vector.getElem_set_ne x.isLt v.isLt diff
      rw [exact]
      simp only [List.mem_cons, Prod.mk.injEq]
      refine and_congr_right (fun _ => forall_congr' fun z => ?_)
      simp [Ne.symm eq]

open NativeGrouping (hardeningInput number oldPrice_number)

variable (es : NativeHardening.Edges n m) (prices : Fin n → ℝ≥0) (k d : Nat)
  (hd : 0 < d) (G A : ℝ≥0) (M H₀ : ℝ)

local notation "I" => hardeningInput es prices k d hd G A M H₀
local notation "answer" => NativeHardening.grouping es prices k d G A

theorem weights_eq : weights es = (I).weights := by
  classical
  unfold RealGroupingGuard.Input.weights weights
  change _ = ((List.ofFn _).filter _).map _
  simp only [List.ofFn_eq_map, List.filter_map, List.map_map]
  apply congrArg
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Function.comp_apply]
  exact not_congr ⟨congrArg (number prices), fun e => NativeGrouping.number_injective prices e⟩

theorem leastWeight_exact : leastWeight 0 es = (I).wmin := by
  rw [RealGroupingGuard.Input.wmin_fold, leastWeight, weights_eq es prices k d hd G A M H₀]
  cases (I).weights <;> rfl

/-- A fixed comparison–addition implementation can supply the scaling map
for this single floor computation. -/
theorem floor_exact (scale : ℝ≥0 → ℝ≥0)
    (ratio : ∀ p, (scale p : ℝ) = (p : ℝ) / (2 * H₀)) :
    (scale (leastWeight 0 es) : ℝ) = (I).floorPrice := by
  rw [ratio, leastWeight_exact es prices k d hd G A M H₀]
  rfl

private noncomputable def links : List (Guard n) :=
  HardMarks.guards es prices (NativeHardening.mask es prices k G A) (GroupingTags.build answer)

private theorem represented {g : RealGroupingGuard.Input.Guard} (valid : g ∈ (I).guards) :
    ∃ x ∈ links es prices k d G A, x.ranked prices = g :=
  HardMarks.guard_represented es prices k d hd G A M H₀
    (HardMarks.native_model es prices k d hd G A M H₀) valid

theorem collect_ranked (hard : Vector Bool n) (Q : Nat → Prop)
    (exactHard : ∀ v, hard.get v = true ↔ (I).hard Q (number prices v))
    (v : Fin n) (p : ℝ≥0) :
    (v,p) ∈ collect prices hard (links es prices k d G A) ↔
      (p : ℝ) ∈ (I).grants Q (number prices v) := by
  classical
  have soft (x : Fin n) : hard.get x = false ↔ ¬ (I).hard Q (number prices x) := by
    rw [← exactHard x]
    exact Bool.eq_false_iff
  rw [collect_mem,RealGroupingGuard.Input.grants,List.mem_map]
  constructor
  · rintro ⟨g,hit,atV,value,hx,hy⟩
    have registered := (HardMarks.guard_ranked es prices k d hd G A M H₀
      (HardMarks.native_model es prices k d hd G A M H₀) g).mp hit
    refine ⟨g.ranked prices,List.mem_filter.mpr
      ⟨registered,decide_eq_true ⟨congrArg (number prices) atV,(soft _).mp hx,(soft _).mp hy⟩⟩,?_⟩
    change ((I).oldPrice (number prices g.pivot) : ℝ) = (p : ℝ)
    rw [oldPrice_number,value]
  · rintro ⟨g,mem,charge⟩
    obtain ⟨registered,cond⟩ := List.mem_filter.mp mem
    obtain ⟨atV,hx,hy⟩ := of_decide_eq_true cond
    obtain ⟨j,jh,rfl⟩ := represented es prices k d hd G A M H₀ registered
    refine ⟨j,jh,NativeGrouping.number_injective prices atV,?_,
      (soft _).mpr hx,(soft _).mpr hy⟩
    change ((I).oldPrice (number prices j.pivot) : ℝ) = (p : ℝ) at charge
    rw [oldPrice_number] at charge
    exact NNReal.coe_injective charge

/-- Allocate one scalar slot per vertex and update only the recipient of
each surviving grant. -/
noncomputable def budgetTable (hard : Vector Bool n) (floor : ℝ≥0) : Vector ℝ≥0 n :=
  merge (collect prices hard (links es prices k d G A)) (Vector.replicate n floor)

def fromPrepared {D : Type*} [LinearOrder D] (prices : Fin n → D) (marks : HardMarks.Prepared n m)
    (floor : D) : Vector D n :=
  merge (collect prices marks.hard marks.guards) (Vector.replicate n floor)

theorem prepared_table (multiplier : ℝ≥0) (old : Vector Bool n) (floor : ℝ≥0) :
    let p := HardMarks.prepareReal es prices k d G A multiplier old
    fromPrepared prices p floor = budgetTable es prices k d G A p.hard floor :=
  rfl

theorem budgetTable_exact (hard : Vector Bool n) (Q : Nat → Prop)
    (exactHard : ∀ v, hard.get v = true ↔ (I).hard Q (number prices v))
    (floor : ℝ≥0) (floorExact : (floor : ℝ) = (I).floorPrice) (v : Fin n) :
    ((budgetTable es prices k d G A hard floor).get v : ℝ) = (I).budget Q (number prices v) := by
  have floorGet : (Vector.replicate n floor).get v = floor := Vector.getElem_replicate v.isLt
  have original := (I).budget_le_iff Q (number prices v)
  have native := merge_le_iff (collect prices hard (links es prices k d G A))
    (Vector.replicate n floor) v
  unfold budgetTable
  apply le_antisymm
  · have bound := (original _).mp le_rfl
    have floormin : (floor : ℝ) ≤ (I).budget Q (number prices v) := by
      rw [floorExact]
      exact bound.1
    have nonneg := floor.property.trans floormin
    rw [← floorExact] at bound
    have upper := (native ((I).budget Q (number prices v)).toNNReal).mpr ⟨by
      rw [floorGet,← NNReal.coe_le_coe,Real.coe_toNNReal _ nonneg]
      exact bound.1,fun p hp => by
        rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ nonneg]
        exact bound.2 _ ((collect_ranked es prices k d hd G A M H₀ hard Q exactHard v p).mp hp)⟩
    exact (NNReal.coe_le_coe.mpr upper).trans_eq (Real.coe_toNNReal _ nonneg)
  · apply (original _).mpr
    have bound := (native _).mp le_rfl
    refine ⟨?_,?_⟩
    · have le := bound.1
      rw [floorGet] at le
      rw [← floorExact]
      exact NNReal.coe_le_coe.mpr le
    intro p hp
    unfold RealGroupingGuard.Input.grants at hp
    obtain ⟨g,hit,rfl⟩ := List.mem_map.mp hp
    have member : ((I).oldPrice g.pivot : ℝ) ∈ (I).grants Q (number prices v) := by
      exact List.mem_map.mpr ⟨g,hit,rfl⟩
    exact NNReal.coe_le_coe.mpr (bound.2 _ ((collect_ranked es prices k d hd G A M H₀ hard Q
      exactHard v ((I).oldPrice g.pivot)).mpr member))

end UndirectedSSSP.HardBudgets
