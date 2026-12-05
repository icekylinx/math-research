import NativeReserveMetricBounds

/-! The sum of child spans and the path through their first named anchors
are each bounded by the parent's actual ordered stream. These are the two
separate charges in a compiled physical packet's income. -/
noncomputable section
namespace UndirectedSSSP.NativePacketSpanBounds
open scoped NNReal
open NativeReserveMetricBounds (span)
variable {A : Type} (dist : A→A→ℝ≥0)

theorem append (xs ys : List A) : span dist xs+span dist ys≤span dist (xs++ys) := by
  induction xs with
  | nil => simp [span]
  | cons a xs ih =>
    cases xs with
    | nil => cases ys with
      | nil => simp [span]
      | cons b ys =>
        simpa only [span,List.cons_append,List.nil_append,zero_add] using
          (le_add_of_nonneg_left (show (0:ℝ≥0)≤dist a b from bot_le) : span dist (b::ys)≤dist a b+span dist (b::ys))
    | cons b xs =>
      change (dist a b+span dist (b::xs))+span dist ys≤dist a b+span dist ((b::xs)++ys)
      rw [add_assoc]
      exact add_le_add le_rfl ih

theorem parts (xs : List (List A)) : (xs.map (span dist)).sum≤span dist xs.flatten := by
  induction xs with
  | nil => simp [span]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatten_cons]
    exact (add_le_add le_rfl ih).trans (append dist x xs.flatten)

variable (triangle : ∀a b c,dist a c≤dist a b+dist b c)

include triangle in
private theorem insert (a b : A) (xs : List A) : span dist (a::xs)≤span dist (a::b::xs) := by
  cases xs with
  | nil => exact zero_le
  | cons c xs =>
    change dist a c+span dist (c::xs)≤dist a b+(dist b c+span dist (c::xs))
    simpa only [add_assoc] using add_le_add (triangle a b c) (le_refl (span dist (c::xs)))

include triangle in
theorem sublist {xs ys : List A} (sub : xs.Sublist ys) :
    span dist xs≤span dist ys ∧ ∀a,span dist (a::xs)≤span dist (a::ys) := by
  induction sub with
  | slnil => exact ⟨le_rfl,fun _ => le_rfl⟩
  | @cons xs ys b h ih =>
    refine ⟨ih.1.trans ?_,fun a => (ih.2 a).trans (insert dist triangle a b ys)⟩
    cases ys with
    | nil => exact le_rfl
    | cons c ys => exact le_add_of_nonneg_left bot_le
  | @cons_cons xs ys b h ih =>
    refine ⟨ih.2 b,?_⟩
    intro a
    change dist a b+span dist (b::xs)≤dist a b+span dist (b::ys)
    exact add_le_add le_rfl (ih.2 b)

theorem heads_sublist (xs : List (List A)) : (xs.filterMap List.head?).Sublist xs.flatten := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    cases x with
    | nil => exact ih
    | cons a x =>
      simp only [List.filterMap_cons,List.head?_cons,List.flatten_cons]
      exact (List.Sublist.cons_cons a (ih.trans (List.sublist_append_right x xs.flatten)))

include triangle in
theorem heads (xs : List (List A)) : span dist (xs.filterMap List.head?)≤span dist xs.flatten :=
  (sublist dist triangle (heads_sublist xs)).1

include triangle in
theorem packet (xs : List (List A)) :
    (xs.map (span dist)).sum+span dist (xs.filterMap List.head?)≤2*span dist xs.flatten := by
  have one := parts dist xs
  have two := heads dist triangle xs
  exact (add_le_add one two).trans_eq (two_mul _).symm

end UndirectedSSSP.NativePacketSpanBounds
