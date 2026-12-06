import NativeExtremeGroups

/-! Projection of the original anchor forest into the actual first/last
clock forest. All finite original registration tests and copied endpoint
IDs survive the embedding exactly, at every real threshold. -/

noncomputable section
namespace UndirectedSSSP.NativeExtremeAnchors
open scoped NNReal
open NativeRegularExtremes (Frame)
open NativeCappedForest (ClockTree)
open OrderedCuts (Location PairLe original rank permits)
open MarkTree (Site)
open NativeOldRegistration (Fibers localTest test)
open NativeRoles (Table Edges)
open NativeCopiedRows (Registered)

def anchor : {old : ClockTree} → (f : Frame old) → Site old → Site f.tree
  | _, .leaf m, _ => .vertex m
  | _, .fork _ _ _ l _, .left u => .right (.left (.left (anchor l u)))
  | _, .fork _ _ _ _ r, .right u => .right (.left (.right (anchor r u)))

theorem rank_order {old : ClockTree} (f : Frame old) (x y : Site old) (le : rank x ≤ rank y) :
    rank (anchor f x) ≤ rank (anchor f y) := by
  induction f with
  | leaf => exact le_rfl
  | fork w first last left right il ir =>
    cases x with
    | left x =>
      cases y with
      | left y =>
        exact Nat.add_le_add_left (il x y le) _
      | right y =>
        have small := OrderedCuts.rank_lt (anchor left x)
        apply Nat.add_le_add_left
        exact small.le.trans (Nat.le_add_right _ _)
    | right x =>
      cases y with
      | left y =>
        have small := OrderedCuts.rank_lt y
        simp only [rank] at le
        omega
      | right y =>
        apply Nat.add_le_add_left
        apply Nat.add_le_add_left
        apply ir
        simpa only [rank,Nat.add_le_add_iff_left] using le

theorem local_exact {old : ClockTree} (f : Frame old) (fee : ℝ) (x y : Site old) :
    localTest fee (anchor f x) (anchor f y) = localTest fee x y := by
  induction f with
  | leaf => cases x; cases y; rfl
  | fork _ _ _ left right il ir =>
    cases x <;> cases y
    · exact il _ _
    · rfl
    · rfl
    · exact ir _ _

variable {trees : Nat → ClockTree} (frames : (i : Nat) → Frame (trees i))

abbrev trees' := fun i => (frames i).tree

def root (x : Location trees) : Location (trees' frames) := ⟨x.tree,anchor (frames x.tree) x.site⟩

theorem ordered (x y : Location trees) (xy : PairLe (original x) (original y)) :
    PairLe (original (root frames x)) (original (root frames y)) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  rcases xy with prior | ⟨same,order⟩
  · exact .inl prior
  · change i=j at same
    subst j
    exact .inr ⟨rfl,rank_order _ x y order⟩

def fibers {n c : Nat} (F : Fibers n c trees) : Fibers n c (trees' frames) where
  last := F.last
  location := fun a j => root frames (F.location a j)
  ordered := fun a i j order => ordered frames _ _ (F.ordered a i j order)

theorem test_exact (fee : ℝ) (x y : Location trees) :
    test fee (root frames x) (root frames y)=test fee x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases h : i=j
  · subst j
    simpa [root,test] using local_exact (frames i) fee x y
  · simp [root,test,h]
    rfl

theorem permits_exact {n m b c : Nat} {es : Edges n m} (F : Fibers n c trees)
    (ε : ℝ) (factor : ℝ≥0) (data : Table n b) (row : Registered es c) :
    NativeOldRegistration.permits (fibers frames F) ε factor data row =
      NativeOldRegistration.permits F ε factor data row :=
  test_exact frames _ _ _

end UndirectedSSSP.NativeExtremeAnchors
