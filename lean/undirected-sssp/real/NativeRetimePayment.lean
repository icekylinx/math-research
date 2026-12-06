import NativePhysicalRetime

/-! Reindex physical callback addresses after the final scale pass.
A reduced backward LCA unit preserves every registered numerical
permission, and every address has the same DFS ordinal as before. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimePayment
open NativeCappedForest (ClockTree)
open NativePhysicalRetime (T original flag)
open NativeScaleClocks (clocks)
open MarkTree (Site)
open OrderedCuts (rank permits)

inductive Fits : ClockTree→ClockTree→Prop where
  | leaf (b : Bool) : Fits (.vertex b) (.vertex b)
  | join {l r L R : ClockTree} {h u : ℝ} : u≤h → h<2*u → Fits l L → Fits r R →
      Fits (.join l h r) (.join L u R)

def forward : {x y : ClockTree}→Fits x y→Site x→Site y
  | .vertex _,.vertex _,_,.vertex _ => .vertex _
  | .join _ _ _,.join _ _ _,h,.left z => .left (forward (by cases h;assumption) z)
  | .join _ _ _,.join _ _ _,h,.right z => .right (forward (by cases h;assumption) z)
  | .vertex _,.join _ _ _,h,_ => nomatch h
  | .join _ _ _,.vertex _,h,_ => nomatch h

def backward : {x y : ClockTree}→Fits x y→Site y→Site x
  | .vertex _,.vertex _,_,.vertex _ => .vertex _
  | .join _ _ _,.join _ _ _,h,.left z => .left (backward (by cases h;assumption) z)
  | .join _ _ _,.join _ _ _,h,.right z => .right (backward (by cases h;assumption) z)
  | .vertex _,.join _ _ _,h,_ => nomatch h
  | .join _ _ _,.vertex _,h,_ => nomatch h

theorem inverse {x y : ClockTree} (h : Fits x y) (a : Site x) : backward h (forward h a)=a := by
  induction h with
  | leaf => cases a;rfl
  | join _ _ _ _ il ir => cases a with
    | left a => exact congrArg Site.left (il a)
    | right a => exact congrArg Site.right (ir a)

theorem onto {x y : ClockTree} (h : Fits x y) (a : Site y) : forward h (backward h a)=a := by
  induction h with
  | leaf => cases a;rfl
  | join _ _ _ _ il ir => cases a with
    | left a => exact congrArg Site.left (il a)
    | right a => exact congrArg Site.right (ir a)

theorem size {x y : ClockTree} (h : Fits x y) : rank.lpack y=rank.lpack x := by
  induction h with
  | leaf => rfl
  | join _ _ _ _ il ir => simp [rank.lpack,il,ir]

theorem ordinal {x y : ClockTree} (h : Fits x y) (a : Site x) : rank (forward h a)=rank a := by
  induction h with
  | leaf => cases a;rfl
  | join _ _ l _ il ir =>
    cases a with
    | left a => exact il a
    | right a => exact congrArg₂ Nat.add (size l) (ir a)

theorem paid {x y : ClockTree} (h : Fits x y) (price : ℝ) (a b : Site x) (ok : permits price a b) :
    permits price (forward h a) (forward h b) := by
  induction h with
  | leaf => cases a;cases b;trivial
  | join smaller _ _ _ il ir =>
    cases a with
    | left a => cases b with
      | left b => exact il a b ok
      | right b => trivial
    | right a => cases b with
      | left b => exact smaller.trans ok
      | right b => exact ir a b ok

theorem aligned {s : T} {t} (data : NativeScaleDivergence.Aligned s t) :
    Fits (original s) (t.erase flag) := by
  induction data with
  | leaf x => exact .leaf _
  | join _ _ lo hi _ _ il ir => exact .join lo hi il ir

def tree (C : Nat) (positive : 0<C) (t : T) := (clocks (NativeScaleMass.native C positive t)).erase flag

end UndirectedSSSP.NativeRetimePayment
