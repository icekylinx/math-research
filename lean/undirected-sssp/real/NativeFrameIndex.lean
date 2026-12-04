import NativeClockLCA
import NativeWarmCorrection

/-! The Euler range minimum of two different leaves is the single middle visit of
their physical LCA. Thus one live frame slot per entered branch suffices for a
constant-size lookup of the true tagged dispatch cut. -/

namespace UndirectedSSSP.NativeFrameIndex

open MarkTree (Site)
open AffordablePlacement (Container)
open NativeClockLCA (size offset visit)
open RangeMin (Attains)

variable {g : MarkTree.Tree ℝ}

/-- The leaf's own slot on equality, or the one middle visit of the first
branch where the paths diverge. This recursion specifies the physical slot. -/
def slot : {g : MarkTree.Tree ℝ} → Site g → Site g → Nat
  | _,.vertex _,.vertex _ => 0
  | _,.left x,.left y => 1+slot x y
  | .join l _ _,.left _,.right _ => size l+1
  | .join l _ _,.right _,.left _ => size l+1
  | .join l _ _,.right x,.right y => size l+2+slot x y

private theorem left_read {α : Type*} {l r : MarkTree.Tree ℝ} {w : ℝ}
    (tag : Container (.join l w r) → α) (d : Int) {i : Nat} (within : i<size l) :
    visit (.join l w r) tag d (1+i) = visit l (fun a => tag (.left a)) (d+1) i := by
  simp [visit,show 1+i≤size l by omega]

private theorem right_read {α : Type*} {l r : MarkTree.Tree ℝ} {w : ℝ}
    (tag : Container (.join l w r) → α) (d : Int) {i : Nat} (within : i<size r) :
    visit (.join l w r) tag d (size l+2+i) = visit r (fun a => tag (.right a)) (d+1) i := by
  simp [visit,show ¬size l+2+i≤size l by omega,show size l+2+i≠size l+1 by omega,
    show size l+2+i<size l+2+size r by omega]

private theorem lower {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) (i : Nat) :
    d ≤ (visit g tag d i).2 := by
  induction g generalizing i d with
  | vertex => exact le_rfl
  | join l w r il ir =>
    unfold visit
    split_ifs <;> first | exact le_rfl |
      (have h := il (fun a => tag (.left a)) (d+1) (i-1); omega) |
      (have h := ir (fun a => tag (.right a)) (d+1) (i-(size l+2)); omega)

private theorem shift (big small : Nat → Int) (off limit : Nat)
    (read : ∀ i<limit, big (off+i)=small i) {a b z : Nat} (aFits : a<limit) (bFits : b<limit)
    (best : Attains big (min (off+a) (off+b)) (max (off+a) (off+b)+1) z) :
    z=off+(z-off) ∧ Attains small (min a b) (max a b+1) (z-off) := by
  have lo := best.1
  have hi := best.2.1
  have stays : z-off<limit := by omega
  have back : off+(z-off)=z := by omega
  refine ⟨back.symm,by omega,by omega,?_⟩
  intro i l r
  have enough := best.2.2 (off+i) (by omega) (by omega)
  rwa [←back,read _ stays,read i (by omega)] at enough

/-- Every range-minimum implementation choosing an attaining Euler index selects the
same slot. In a cross-child interval the other two occurrences of the LCA are absent. -/
theorem unique_slot {α : Type*} (g : MarkTree.Tree ℝ) (tag : Container g → α) (d : Int) (x y : Site g)
    (z : Nat) (best : Attains (fun i => (visit g tag d i).2) (min (offset x) (offset y))
      (max (offset x) (offset y)+1) z) : z = slot x y := by
  induction g generalizing z d with
  | vertex m =>
    cases x; cases y
    have hi := best.2.1
    simpa [offset,slot] using hi
  | join l w r il ir =>
    have cross (a : Site l) (b : Site r)
        (chosen : Attains (fun i => (visit (.join l w r) tag d i).2)
          (min (1+offset a) (size l+2+offset b)) (max (1+offset a) (size l+2+offset b)+1) z) :
        z=size l+1 := by
      have al := NativeClockLCA.offset_lt a
      have bl := NativeClockLCA.offset_lt b
      have lo := chosen.1
      have hi := chosen.2.1
      have isMin := chosen.2.2 (size l+1) (by omega) (by omega)
      have middle : visit (.join l w r) tag d (size l+1) = (tag .here,d) := by simp [visit]
      dsimp only at isMin
      rw [middle] at isMin
      by_cases left : z≤size l
      · have val : 1+(z-1)=z := by omega
        rw [←val,left_read tag d (show z-1<size l by omega)] at isMin
        have depth := lower l (fun a => tag (.left a)) (d+1) (z-1)
        omega
      · by_contra wrong
        have val : size l+2+(z-(size l+2))=z := by omega
        rw [←val,right_read tag d (show z-(size l+2)<size r by omega)] at isMin
        have depth := lower r (fun a => tag (.right a)) (d+1) (z-(size l+2))
        omega
    cases x <;> cases y
    · rename_i a b
      obtain ⟨back,part⟩ := shift (fun i => (visit (.join l w r) tag d i).2)
        (fun i => (visit l (fun a => tag (.left a)) (d+1) i).2) 1 (size l)
        (fun _ h => congrArg Prod.snd (left_read tag d h)) (NativeClockLCA.offset_lt a) (NativeClockLCA.offset_lt b) best
      exact back.trans (congrArg (1+·) (il _ _ a b _ part))
    · exact cross _ _ best
    · rename_i a b
      apply cross b a
      simpa only [offset,min_comm,max_comm] using best
    · rename_i a b
      obtain ⟨back,part⟩ := shift (fun i => (visit (.join l w r) tag d i).2)
        (fun i => (visit r (fun a => tag (.right a)) (d+1) i).2) (size l+2) (size r)
        (fun _ h => congrArg Prod.snd (right_read tag d h)) (NativeClockLCA.offset_lt a) (NativeClockLCA.offset_lt b) best
      exact back.trans (congrArg (size l+2+·) (ir _ _ a b _ part))

/-- The two cached leaf offsets and one RMQ directly identify the dynamic frame's
numeric address. No type-level ancestor path is traversed after the query. -/
theorem query_slot (x y : Site g) :
    NativeClockLCA.sampleIndex (NativeClockLCA.prepare g) (offset x) (offset y) = slot x y :=
  unique_slot g _ _ x y _ (NativeClockLCA.sample_min x y)

end UndirectedSSSP.NativeFrameIndex
