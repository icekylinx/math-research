import NativeExteriorResidency

/-! Sum the actual native cursor emissions over arbitrary chronological
exterior and aligned interior pauses. Skipped exterior cells carry no
charge. The resulting lifetime contains at most twice the original
one-call nominal credit, without a factor for the number of pauses. -/
noncomputable section
namespace UndirectedSSSP.NativeExteriorVisits
open NativeAlignment (OnGrid)
open NativeExteriorCursor (Admissible balance extra)
open NativeLocalCursor (Grid Cursor resume visit credit)
open NativeCursorAlignment (Stored)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Windows (g : Grid) (native exterior q : ℝ) : ℝ→List (ℝ×Cut ℝ)→Prop
  | _,[] => True
  | start,(lo,hi)::more => start≤lo ∧ lo≤hi.endpoint ∧ Admissible g native exterior q hi ∧ Windows g native exterior q hi.endpoint more

theorem balance_anti (g : Grid) (o q a b : ℝ) (order : a≤b) (c : Cursor) :
    balance g o q b c≤balance g o q a c := by
  cases c with
  | none => rfl
  | some x => exact Nat.add_le_add_left (NativeExteriorCursor.anti g o q x a b order) _

theorem one (g : Grid) (native exterior q lo : ℝ) (hi : Cut ℝ) (c : Cursor)
    (wide : g.width≤q) (order : lo≤hi.endpoint) (allowed : Admissible g native exterior q hi) (store : Stored g native c) :
    (resume g lo hi c).cells.length+balance g exterior q hi.endpoint (resume g lo hi c).next≤balance g exterior q lo c ∧
    Stored g native (resume g lo hi c).next := by
  cases c with
  | none => exact ⟨le_refl _,store⟩
  | some x =>
    exact ⟨NativeExteriorCursor.charged g native exterior q lo hi x wide order allowed (store x rfl),
      (NativeCappedClockRegular.scan_grid g native lo hi x (store x rfl)).1⟩

theorem actual (g : Grid) (native exterior q : ℝ) (wide : g.width≤q) (start : ℝ) (parents : List (ℝ×Cut ℝ))
    (slots : Windows g native exterior q start parents) (c : Cursor) (store : Stored g native c) :
    (visit g parents c).emitted≤balance g exterior q start c := by
  induction parents generalizing start c with
  | nil => exact Nat.zero_le _
  | cons pair later ih =>
    obtain ⟨lo,hi⟩ := pair
    obtain ⟨bound,range,allowed,rest⟩ := slots
    obtain ⟨cost,after⟩ := one g native exterior q lo hi c wide range allowed store
    exact ((Nat.add_le_add_left (ih hi.endpoint rest _ after) _).trans cost).trans (balance_anti g exterior q start lo bound c)

theorem twice (g : Grid) (native exterior q : ℝ) (wide : g.width≤q) (start : ℝ) (parents : List (ℝ×Cut ℝ))
    (slots : Windows g native exterior q start parents) (c : Cursor) (store : Stored g native c) :
    (visit g parents c).emitted≤2*credit g c :=
  (actual g native exterior q wide start parents slots c store).trans (NativeExteriorCursor.cap g exterior q start c)

end UndirectedSSSP.NativeExteriorVisits
