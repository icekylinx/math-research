import NativeSubatomClockSpacing

/-! On either side of an actual normalized meeting, the queried
strict child is contained in a strict cut of the original rounded
metric at the selected unit. Throughout an equal-unit chain the
same integer is inherited. At the first drop the original metric
height is strictly below twice the smaller unit. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockCut
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric)
open NativeScaleDivergence (Diverges)
open NativeSubatomOrdinalBands (record stamp)
open NativeSubatomClockSpacing (Bands)
variable {n b : Nat} (unit : Fin b→ℝ≥0)
local notation "T" => Tree n (Fin b) Metric

def Low (u : ℝ≥0) (m : Metric) := m.height<(u:ℝ)

theorem plateau (p k : Fin b) (same : unit p=unit k) (t : T) (spacing : Bands unit (some p) t)
    (rounding : ∀e∈t.links,e.height.height<2*(unit e.id:ℝ)) (x y : Fin n)
    (cut : (record unit (some k) t).Cut (·<k) x y) : t.Cut (Low (unit k)) x y := by
  induction t generalizing p with
  | leaf => exact cut
  | join l e r il ir =>
    rcases spacing.2.1 p rfl with equal|half
    · have stays : stamp unit (some k) e.id=k := ite_eq_left (same.symm.trans equal.symm)
      rw [record,stays] at cut
      rcases cut with left|right|⟨no,_,_⟩
      · exact .inl (il e.id (equal.trans same) spacing.2.2.1 (fun a m => rounding a (List.mem_cons_of_mem _ (List.mem_append_left _ m))) left)
      · exact .inr (.inl (ir e.id (equal.trans same) spacing.2.2.2 (fun a m => rounding a (List.mem_cons_of_mem _ (List.mem_append_right _ m))) right))
      · exact (lt_irrefl _ no).elim
    · have small : 2*(unit e.id:ℝ)≤(unit k:ℝ) := by exact_mod_cast half.trans_eq same
      have h := (rounding e List.mem_cons_self).trans_le small
      have both := Tree.cut_inside _ _ cut
      rw [NativeSubatomOrdinalBands.leaves] at both
      exact .inr (.inr ⟨h,both⟩)

theorem localCut (prior env : Option (Fin b)) (t : T) (spacing : Bands unit env t)
    (rounding : ∀e∈t.links,e.height.height<2*(unit e.id:ℝ)) (unique : t.leaves.Nodup) (order : (record unit prior t).Ordered)
    (x y w : Fin n) (e) (d : Diverges x y (record unit prior t) e) (c : (record unit prior t).Cut (·<e.height) x w) :
    t.Cut (Low (unit e.height)) x w := by
  induction t generalizing prior env e with
  | leaf => cases d
  | join l a r il ir =>
    let k := stamp unit prior a.id
    have u := NativeSubatomOrdinalBands.price_at unit prior a.id
    have lr := fun e (m : e∈l.links) => rounding e (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    have rr := fun e (m : e∈r.links) => rounding e (List.mem_cons_of_mem _ (List.mem_append_right _ m))
    obtain ⟨ul,ur,apart⟩ := List.nodup_append.mp unique
    have recordSep (v : Fin n) (left : v∈(record unit (some k) l).leaves) (right : v∈(record unit (some k) r).leaves) : False := by
      rw [NativeSubatomOrdinalBands.leaves] at left right
      exact apart _ left _ right rfl
    rw [record] at d c order
    cases d with
    | left atE =>
      rcases c with yes|no|⟨high,_,_⟩
      · exact .inl (il _ _ spacing.2.2.1 lr ul order.1 _ atE yes)
      · exact (recordSep x (NativeSubatomMeetingCuts.ends atE).1 (Tree.cut_inside _ _ no).1).elim
      · exact ((order.2.2 _ (List.mem_append_left _ atE.member)).not_gt high).elim
    | right atE =>
      rcases c with no|yes|⟨high,_,_⟩
      · exact (recordSep x (Tree.cut_inside _ _ no).1 (NativeSubatomMeetingCuts.ends atE).1).elim
      · exact .inr (.inl (ir _ _ spacing.2.2.2 rr ur order.2.1 _ atE yes))
      · exact ((order.2.2 _ (List.mem_append_right _ atE.member)).not_gt high).elim
    | across _ _ | back _ _ =>
      rcases c with yes|yes|⟨no,_,_⟩
      · exact .inl (plateau unit a.id k u.symm l spacing.2.2.1 lr _ _ yes)
      · exact .inr (.inl (plateau unit a.id k u.symm r spacing.2.2.2 rr _ _ yes))
      · exact (lt_irrefl _ no).elim

end UndirectedSSSP.NativeSubatomClockCut
