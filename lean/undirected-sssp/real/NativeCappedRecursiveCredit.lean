import NativeCappedWaitingVisit

/-! A rank interval carries no descendant balance of its own. Each
unopened child has its fixed subtree allowance in one clear bit. Each
retained hot child contributes its actual remaining credit. Saved
balances at every depth decrease under outside key writes. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeCappedRecursiveCredit
open scoped NNReal BigOperators
open NativeColdProgram (Program Group Saved Loop fresh)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeClockGaps (Anchors)
open NativeColdOrder (Item)
open NativeCappedShape (Shape embed)
open NativeCappedWaitingCash (income)
open NativeCappedWaitingCursor (left)
open NativeSplitBlocks (Index)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def dormant (budget : Fin (m+1) → ℝ) (bits : Vector Bool (m+1)) := ∑i, if bits.get i then 0 else budget i

def active (value : M → ℝ) (xs : List (Item M h m)) : ℝ :=
  (xs.map (fun | .cold _ => 0 | .hot _ memo => value memo)).sum

theorem active_mono (u v : M → ℝ) (le : ∀x,u x≤v x) (xs : List (Item M h m)) : active u xs≤active v xs := by
  induction xs with
  | nil => exact le_rfl
  | cons head tail ih => cases head <;> simp only [active,List.map_cons,List.sum_cons] at * <;> gcongr; apply le

theorem use (b : Fin (m+1) → ℝ) (tags : Vector Bool (m+1)) (i : Fin (m+1)) (unused : tags.get i=false) :
    dormant b (NativeGapRelease.mark tags i)+b i=dormant b tags := by
  classical
  unfold dormant
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ (fun i => if tags.get i then 0 else b i) (Finset.mem_univ i)]
  simp only [NativeCappedMarks.get,ite_true,unused,Bool.false_eq_true,ite_false,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.ne_of_mem_erase hj]

def budget : (k : Nat) → {t : MarkTree.Tree ℝ} → Program G pts h k t → ℝ
  | 0,_,_ => 0
  | _+1,_,.inl _ => 0
  | k+1,_,.inr g => income g.gaps g.width g.reserve/g.width + ∑i,budget k (g.child i)

variable (slots : Handles A h) (leaders : Array (Index h))
def balance : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) → (name : Site t → Option A) →
    Shape slots leaders k p name → Saved k p → State A T full h → ℝ
  | 0,_,_,_,_,_,_ => 0
  | _+1,_,.inl _,_,_,_,_ => 0
  | k+1,_,.inr g,name,shape,mem,s =>
    let self := match mem.cursor with
      | none => income g.gaps g.width g.reserve
      | some last => left shape.1.bands g.gaps g.width (some last) (⟨s,mem.opened,mem.items⟩ : Loop _ _ _ _ _ _)
    self/g.width + dormant (fun i => budget k (g.child i)) mem.opened +
      active (fun (b : NativeCappedChildService.Memo g) =>
        balance k (g.child b.1) (name ∘ embed (g.route b.1)) (shape.2 b.1) b.2 s) mem.items

theorem initial (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (z : ℝ) (s : State A T full h) : balance slots leaders k p name shape (fresh k p z) s=budget k p := by
  cases k with
  | zero => rfl
  | succ k => cases p with
    | inl => rfl
    | inr g => simp [balance,budget,fresh,dormant,active]

theorem outside (k : Nat) {t} (p : Program G pts h k t) (name : Site t → Option A) (shape : Shape slots leaders k p name)
    (mem : Saved k p) (s u : State A T full h) (low : ∀a,u.store.machine.key a≤s.store.machine.key a) :
    balance slots leaders k p name shape mem u≤balance slots leaders k p name shape mem s := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih => cases p with
    | inl => exact le_rfl
    | inr g =>
      simp only [balance]
      apply add_le_add _ (active_mono _ _ (fun b => ih _ _ _ _) mem.items)
      apply add_le_add_left
      apply div_le_div_of_nonneg_right _ g.positive.le
      cases present : mem.cursor with
      | none => exact le_rfl
      | some last => exact NativeCappedWaitingCursor.outside shape.1.bands g.gaps g.width (some last) _ _ rfl rfl low

end UndirectedSSSP.NativeCappedRecursiveCredit
