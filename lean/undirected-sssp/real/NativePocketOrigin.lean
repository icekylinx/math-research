import NativeGraftRanks

/-! Invert the typed leaf map of the single-pass capped graft. This
recovers a pocket and its local leaf without allocating a new tree. -/

namespace UndirectedSSSP.NativePocketOrigin
open NativeZeroGraft (Shell plain item port put clip point roof)
open NativeCappedForest (ClockTree cap capSite)
open MarkTree (Site)
variable {A : Type*}

def undo (h : ℝ) : (t : ClockTree)→Site (cap h t)→Site t
  | .vertex _,.vertex b => .vertex b
  | .join l _ _,.left x => .left (undo h l x)
  | .join _ _ r,.right x => .right (undo h r x)

theorem undo_at (h : ℝ) {t : ClockTree} (x : Site t) : undo h t (capSite h x)=x := by
  induction x with
  | vertex => rfl
  | left _ ih => exact congrArg Site.left ih
  | right _ ih => exact congrArg Site.right ih

def back (b : Option ℝ) (t : ClockTree) : Site (clip b t)→Site t :=
  match b with
  | none => id
  | some h => undo h t

theorem back_at (b : Option ℝ) {t : ClockTree} (x : Site t) : back b t (point b x)=x := by
  cases b with
  | none => rfl
  | some h => exact undo_at h x

def find (patch : A→ClockTree) : (s : Shell A)→(b : Option ℝ)→Site (put patch s b)→
    (x : Site (plain s)) ×' Site (patch (item s x))
  | .pocket a,b,y => ⟨.vertex false,back b (patch a) y⟩
  | .branch l h _,b,.left y =>
    let p := find patch l (some (roof b h)) y
    ⟨.left p.1,p.2⟩
  | .branch _ h r,b,.right y =>
    let p := find patch r (some (roof b h)) y
    ⟨.right p.1,p.2⟩

theorem exact (patch : A→ClockTree) (s : Shell A) (b : Option ℝ) (x : Site (plain s)) (u : Site (patch (item s x))) :
    find patch s b (port patch s b x u)=⟨x,u⟩ := by
  induction s generalizing b with
  | pocket a =>
    cases x
    change (⟨.vertex false,back b _ (point b u)⟩ : (x : Site (plain (Shell.pocket a))) ×' Site (patch (item _ x)))=_
    rw [back_at]
  | branch l h r il ir =>
    cases x with
    | left x =>
      let lift (p : (v : Site (plain l)) ×' Site (patch (item l v))) :
          (v : Site (plain (l.branch h r))) ×' Site (patch (item (l.branch h r) v)) := ⟨.left p.1,p.2⟩
      exact congrArg lift (il (some (roof b h)) x u)
    | right x =>
      let lift (p : (v : Site (plain r)) ×' Site (patch (item r v))) :
          (v : Site (plain (l.branch h r))) ×' Site (patch (item (l.branch h r) v)) := ⟨.right p.1,p.2⟩
      exact congrArg lift (ir (some (roof b h)) x u)

end UndirectedSSSP.NativePocketOrigin
