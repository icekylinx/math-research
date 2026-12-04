import NativeWarmCorrection

/-! Persistent child opening and multilevel warm alignment. The physical parent cursor
and its containing slice supply the next nominal boundary. Backtracking uses a
comparison and a subtraction per step; the Archimedean rank occurs only in termination. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmFrames

open NativeAlignment (OnGrid)
open NativeCuts (Cut Slice)
open NativeSchedule (clipped lowerCut Layout Window)
open NativeCutPatches (Index Visit)
open NativeWarmPaths (Spine)
open NativeWarmProjection (projected)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def seek (w : ℝ) (positive : 0 < w) (z b : ℝ) : ℝ × Nat :=
  if done : b ≤ z then (b,0) else
    let old := seek w positive z (b-w)
    (old.1,old.2+1)
termination_by ArchiveRoot.budget (-b) (-z) w positive
decreasing_by
  have before := ArchiveRoot.advances (-b) (-z) w positive (by linarith)
  rw [show -(b-w) = -b+w by ring]
  exact before

private theorem seek_agrees (w : ℝ) (positive : 0 < w) (z b : ℝ) (fuel : Nat)
    (enough : b-(fuel:ℝ)*w ≤ z) : seek w positive z b = NativeAlignment.rewind w z fuel b := by
  induction fuel generalizing b with
  | zero =>
    have done : b ≤ z := by simpa using enough
    rw [seek.eq_def]
    simp [done,NativeAlignment.rewind]
  | succ fuel ih =>
    rw [seek.eq_def, NativeAlignment.rewind]
    by_cases done : b ≤ z
    · simp [done,not_lt.mpr done]
    · have back := lt_of_not_ge done
      simp only [done,back,↓reduceDIte,↓reduceIte]
      rw [ih (b-w) (by push_cast at enough; linarith)]

/-- A grid records the persistent origin chosen on its first opening. -/
structure Grid where
  origin : ℝ
  width : ℝ
  positive : 0 < width

/-- The retained parent cell is precisely the cursor cell containing the physical
opening offer. A normalized ratio or a short lifetime is the geometric input. -/
structure Opening (parent : Grid) where
  cell : Nat
  parentLo : ℝ
  parentHi : Cut ℝ
  parentCap : Cut ℝ
  first : ℝ
  span : ℝ
  width : ℝ
  positive : 0 < width
  inside : (clipped parent.origin parent.width cell parentLo parentHi parentCap).Contains first
  normalized : (∃ m : Nat, parent.width=(m:ℝ)*width) ∨ 2*span < parent.width

def Opening.boundary {parent : Grid} (o : Opening parent) :=
  (clipped parent.origin parent.width o.cell o.parentLo o.parentHi o.parentCap).nominal + parent.width

def Opening.initialize {parent : Grid} (o : Opening parent) : Grid × Nat :=
  if o.first+o.span < o.boundary then (⟨o.first,o.width,o.positive⟩,1) else
    let cursor := seek o.width o.positive o.first o.boundary
    (⟨cursor.1,o.width,o.positive⟩,cursor.2+2)

def Opening.grid {parent : Grid} (o : Opening parent) : Grid := o.initialize.1

private theorem boundary_spec {p : Grid} (o : Opening p) :
    o.first < o.boundary ∧ o.boundary ≤ o.first+p.width := by
  have range := ((NativeSchedule.clipped_contains ..).mp o.inside).1
  change o.first < p.origin+(o.cell:ℝ)*p.width+p.width ∧
    p.origin+(o.cell:ℝ)*p.width+p.width ≤ o.first+p.width
  exact ⟨range.2,by linarith [range.1]⟩

private theorem grid_agrees {p : Grid} (o : Opening p) (fuel : Nat)
    (enough : o.boundary-(fuel:ℝ)*o.width ≤ o.first) :
    o.grid.origin = NativeAlignment.origin o.first o.span o.boundary o.width fuel ∧ o.grid.width=o.width := by
  by_cases skip : o.first+o.span < o.boundary
  · simp [Opening.grid,Opening.initialize,NativeAlignment.origin,skip]
  · simp [Opening.grid,Opening.initialize,NativeAlignment.origin,skip,seek_agrees _ _ _ _ fuel enough]

/-- The actual number of comparisons/subtractions used when opening the child is
bounded by its own lifetime. A far-away boundary is skipped after one comparison. -/
theorem opening_work {p : Grid} (o : Opening p) (nonnegative : 0 ≤ o.span) :
    (o.initialize.2:ℝ)*o.width ≤ o.span+3*o.width := by
  by_cases skip : o.first+o.span < o.boundary
  · simp [Opening.initialize,skip]
    linarith [o.positive]
  · let cap := ArchiveRoot.capacity o.first o.boundary o.width o.positive
    have covered : o.boundary ≤ o.first+(cap.val:ℝ)*o.width := cap.property
    have enough : o.boundary-(cap.val:ℝ)*o.width ≤ o.first := by linarith
    have count := NativeAlignment.opening_cost o.first o.span o.boundary o.width cap.val o.positive
      (boundary_spec o).1.le (le_of_not_gt skip) enough
    simp only [Opening.initialize,skip,↓reduceIte,seek_agrees _ _ _ _ cap.val enough,Nat.cast_add,Nat.cast_ofNat]
    linarith

/-- Every later nominal parent boundary inside the child's lifetime lies on the
grid returned by initialization. No caller supplies a boundary index, rewind
budget, or parent/child index correspondence. -/
theorem inherit_grid {p : Grid} (o : Opening p) {t : ℝ} (parentGrid : OnGrid p.origin p.width t)
    (past : o.first<t) (future : t≤o.first+o.span) : OnGrid o.grid.origin o.grid.width t := by
  obtain ⟨i,eq⟩ := parentGrid
  have inCell := ((NativeSchedule.clipped_contains ..).mp o.inside).1
  have order : o.cell < i := by
    by_contra! before
    have low : (i:ℝ) ≤ o.cell := by exact_mod_cast before
    have smaller := mul_le_mul_of_nonneg_right low p.positive.le
    linarith [inCell.1]
  let n := i-(o.cell+1)
  have add : (i:ℝ) = (o.cell:ℝ)+1+(n:ℝ) := by exact_mod_cast (show i = o.cell+1+n by dsimp [n]; omega)
  have value : t = o.boundary+(n:ℝ)*p.width := by
    change t = (p.origin+(o.cell:ℝ)*p.width+p.width)+(n:ℝ)*p.width
    rw [eq,add]
    ring
  let cap := ArchiveRoot.capacity o.first o.boundary o.width o.positive
  have covered : o.boundary ≤ o.first+(cap.val:ℝ)*o.width := cap.property
  have enough : o.boundary-(cap.val:ℝ)*o.width ≤ o.first := by linarith
  obtain ⟨base,pitch⟩ := grid_agrees o cap.val enough
  rw [base,pitch,value]
  exact NativeAlignment.parent_boundary _ _ _ _ _ cap.val (boundary_spec o).1 o.positive p.positive
    enough o.normalized n (value ▸ future)

/-- A chain keeps each actual child opening and its selected persistent grid. -/
inductive Chain : Grid → Grid → Type where
  | root (g : Grid) : Chain g g
  | descend {first p : Grid} (path : Chain first p) (o : Opening p) : Chain first o.grid

/-- The lower and upper inequalities can come from different physical visits. -/
def Chain.spans {first last : Grid} (path : Chain first last) (before after : ℝ) : Prop :=
  match path with
  | .root _ => True
  | .descend prev o => prev.spans before after ∧ o.first≤before ∧ after≤o.first+o.span

theorem Chain.aligned {first last : Grid} (chain : Chain first last) {t a b : ℝ}
    (ranging : chain.spans a b) (near : a<t) (far : t≤b) (base : OnGrid first.origin first.width t) :
    OnGrid last.origin last.width t := by
  induction chain with
  | root => exact base
  | descend earlier opening ih =>
    exact inherit_grid opening (ih ranging.1) (ranging.2.1.trans_lt near) (far.trans ranging.2.2)

/-- The shallow endpoint in an actual three-callback native log is ordinary and
propagates across arbitrarily many intervening normalized parent/child openings. -/
theorem bracketed_chain {σ : Type*} {l r : MarkTree.Tree ℝ} (width : ℝ) (positive : 0 < width)
    (window : σ → Option Window) (left : Layout σ l) (right : Layout σ r) (idx : Index (.join l width r))
    (p : Spine (.join l width r)) (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (serial : Nat)
    (state : σ) (frame : Window) (opened : window state = some frame) {a b c : Visit (.join l width r)}
    (fired : [a,b,c].Sublist (NativeCutPatches.run
      (NativeSchedule.compile (.node width positive window left right) lo hi bounds) idx serial state).2)
    (past : 1 < p.position a.path.site) (atRoot : p.position b.path.site = 1) (future : 1 < p.position c.path.site)
    {last : Grid} (chain : Chain ⟨frame.origin,width,positive⟩ last) (live : chain.spans a.event.key c.event.key) :
    OnGrid last.origin last.width (projected p b).cut.endpoint := by
  obtain ⟨i,cut⟩ := NativeWarmGrid.bracketed_boundary width positive window left right idx p lo hi bounds serial
    state frame opened fired past atRoot future
  obtain ⟨early,late⟩ := NativeWarmBrackets.bracketed_keys
    (NativeSchedule.compile (.node width positive window left right) lo hi bounds) idx p serial state fired
    (atRoot ▸ past) (atRoot ▸ future)
  rw [cut] at early late ⊢
  exact chain.aligned live (lt_of_not_ge early) (by simpa [lowerCut,Cut.Admits] using late) ⟨i,rfl⟩

end UndirectedSSSP.NativeWarmFrames
