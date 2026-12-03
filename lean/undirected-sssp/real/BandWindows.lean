import SparseBands

/-! Total size of the permanent band windows. A support edge can occur in
at most four clipped subgraphs, including equality at both outer boundaries. -/
namespace UndirectedSSSP.BandWindows
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
variable {n m : Nat}

theorem at_most_four (gamma w : ℝ≥0) (large : 1<gamma) (xs : List ℝ≥0)
    (separate : xs.Pairwise (fun a b => gamma*a≤b)) (positive : ∀ a∈xs, 0<a)
    (bounds : ∀ a∈xs, a≤gamma*w ∧ w≤gamma^2*a) : xs.length≤4 := by
  rcases xs with _ | ⟨a,xs⟩
  · norm_num
  rcases xs with _ | ⟨b,xs⟩
  · norm_num
  rcases xs with _ | ⟨c,xs⟩
  · norm_num
  rcases xs with _ | ⟨d,xs⟩
  · norm_num
  rcases xs with _ | ⟨e,xs⟩
  · norm_num
  exfalso
  obtain ⟨first,s₁⟩ := List.pairwise_cons.mp separate
  obtain ⟨second,s₂⟩ := List.pairwise_cons.mp s₁
  obtain ⟨third,s₃⟩ := List.pairwise_cons.mp s₂
  obtain ⟨fourth,_⟩ := List.pairwise_cons.mp s₃
  have g4 : gamma*(gamma*(gamma*(gamma*a)))≤e :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (first b (List.mem_cons_self ..)) zero_le) zero_le) zero_le).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (second c (List.mem_cons_self ..)) zero_le) zero_le).trans
    ((mul_le_mul_of_nonneg_left (third d (List.mem_cons_self ..)) zero_le).trans (fourth e (List.mem_cons_self ..))))
  have lower := (bounds a (List.mem_cons_self ..)).2
  have upper := (bounds e (by simp)).1
  have three := upper.trans (mul_le_mul_of_nonneg_left lower (show 0 ≤ gamma from zero_le))
  have pos : 0<a := positive _ (List.mem_cons_self ..)
  have gpos : 0<gamma := zero_lt_one.trans large
  have strict := lt_mul_of_one_lt_left (mul_pos gpos (mul_pos gpos (mul_pos gpos pos))) large
  apply (not_lt_of_ge (g4.trans three))
  simpa [pow_two,mul_assoc] using strict

noncomputable def windows (es : Edges n m) (w : ℝ≥0) :=
  (PermanentBands.selected es).filter (fun a => decide (a≤PermanentBands.ratio n*w ∧ w≤(PermanentBands.ratio n)^2*a))

theorem four (es : Edges n m) (positive : ∀ i, 0<(es.get i).weight) (w : ℝ≥0) :
    (windows es w).length≤4 := by
  let g := PermanentBands.ratio n
  let ok := fun a => decide (a≤g*w ∧ w≤g^2*a)
  have sep := PermanentBands.separation g (PermanentBands.ratio_large n).le (PermanentBands.weights es) none
  apply at_most_four g w (PermanentBands.ratio_large n) _ (sep.filter ok)
  · intro a h
    have entry := PermanentBands.starts_sub g (PermanentBands.weights es) none (List.mem_filter.mp h).1
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp entry)
    exact positive i
  · intro a h; exact of_decide_eq_true (List.mem_filter.mp h).2

theorem total_edges (es : Edges n m) (positive : ∀ i, 0<(es.get i).weight) (ids : List (Fin m)) :
    (ids.map (fun i => (windows es (es.get i).weight).length)).sum≤4*ids.length := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have limit := four es positive (es.get i).weight
    omega

theorem retained_in_window (es : Edges n m)
    (ids : List (Fin m)) {a : ℝ≥0} (h : a∈PermanentBands.selected es)
    {j : Fin ids.length} (keep : j∈TrimmedMetric.ids
      (SparseBands.quotient es ids (a/PermanentBands.ratio n)) (a*(PermanentBands.ratio n)^2)) :
    a∈windows es (es.get (ids.get j)).weight := by
  let gamma := PermanentBands.ratio n
  let x := ids.get j
  let q := SparseBands.qmap es (a/gamma)
  have entry : (SparseBands.quotient es ids (a/gamma)).get j =
      ⟨q (es.get x).left,q (es.get x).right,(es.get x).weight⟩ := by
    change (ThresholdComponents.quotient (SupportNames.pack es ids) q)[j.val] = _
    rw [ThresholdComponents.quotient,Vector.getElem_map,SupportNames.pack,Vector.getElem_ofFn]
  obtain ⟨neq,short⟩ := of_decide_eq_true (List.mem_filter.mp keep).2
  rw [entry] at neq short
  have wgt : a/gamma≤(es.get x).weight := le_of_not_gt fun low => neq (SparseBands.small_identified es low)
  have left := (div_le_iff₀ (zero_lt_one.trans (PermanentBands.ratio_large n))).mp wgt
  exact List.mem_filter.mpr ⟨h,decide_eq_true ⟨by simpa [gamma,x,mul_comm] using left,by simpa [gamma,x,mul_comm] using short⟩⟩

end UndirectedSSSP.BandWindows
