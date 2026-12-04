import NativeWarmStackPositions

/-! Compare a saved warm minimum with an observer inside its own branching
frame. Enabled tickets and selected exact keys coincide, also at clipped first
cells, a permanent closed cap and singleton intervals. -/

noncomputable section
namespace UndirectedSSSP.NativeSavedStack

open NativeCuts (Cut Slice)
open NativeSchedule (lowerCut meet)
open NativeWarmProjection (Region Position Windowed Ordered projected)
open NativeWarmResidency (Entry)
open NativeWarmKeys (exactKey)
open NativeWarmStackPositions (Frame Encloses lower upper)
open NativeWarmPaths (Spine)
open NativeAlignment (OnGrid)
open NativeWarmCorrection (locate)
open NativeCutPatches (Visit Index)
open MarkTree (Site)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

private def leftAt (e : Entry) (l : ℝ) := max l e.first
private def rightAt (e : Entry) (l : ℝ) := meet (lowerCut (l+e.width)) ⟨e.cap,true⟩

private def position (e : Entry) (l : ℝ) : Position :=
  if e.left then ⟨lowerCut (leftAt e l),.left e.depth⟩ else ⟨rightAt e l,.right e.depth⟩

private theorem high_bound (e : Entry) (l : ℝ) : (rightAt e l).Included (lowerCut (l+e.width)) :=
  fun {_} hit => ((NativeSchedule.meet_iff ..).mp hit).1

private theorem low_bound (e : Entry) (l : ℝ) : (lowerCut l).Included (lowerCut (leftAt e l)) :=
  NativeSchedule.open_le (le_max_left ..)

private theorem faces (f : Frame) {p d} (h : Encloses f p d) :
    (lowerCut f.cell.lower).Included f.cut ∧ f.cut.Included f.cell.rightCut := by
  have ineq := NativeSchedule.openBelow h.inside.nonempty
  cases a : f.left <;> cases b : f.matched <;> simp only [Frame.cut,NativeCuts.Slice.admission,a,b,Bool.or_self,
    Bool.false_or,Bool.or_false,Bool.false_eq_true,↓reduceIte] <;> exact ⟨by first | exact ineq | exact Cut.inc_refl _,by first | exact ineq | exact Cut.inc_refl _⟩

/-- The first usable endpoint is inside any earlier rejected on-stack
dispatch in the sense of open-cut inclusion. A still-rejected value,
including after later decreases, therefore cannot lie below it. -/
theorem prior_lower (e : Entry) (good : e.Sound) {base : ℝ} {cut : Cut ℝ}
    (saved : e.status=.saved base cut) (f : Frame) {p d} (h : Encloses f p d)
    (was : cut=f.cut) (first : e.first≤f.cell.lower) : e.first≤e.minimum := by
  have facts := good.2
  rw [saved] at facts
  have failed := facts.2.2.1
  rw [was] at failed
  exact le_of_not_gt fun lt => failed ((faces f h).1 ((NativeSchedule.open_le first) (v:=e.minimum) (not_le.mpr lt)))

/-- These are the actual lower and upper faces of an inhabited, aligned
native slice, including the inherited first cut and permanent cutoff. -/
structure Shape (e : Entry) (origin : ℝ) (f : Frame) : Prop where
  on : OnGrid origin e.width f.cell.nominal
  lower : f.cell.lower=leftAt e f.cell.nominal
  upper : f.cell.rightCut=rightAt e f.cell.nominal

theorem clipped (e : Entry) {origin parentLo : ℝ} {parentHi : Cut ℝ} (i : Nat) (f : Frame)
    (same : f.cell=NativeSchedule.clipped origin e.width i parentLo parentHi ⟨e.cap,true⟩)
    (positive : 0<e.width) {z : ℝ} (inhabited : f.cell.Contains z) (first : e.first≤parentLo)
    (lo : parentLo=e.first ∨ OnGrid origin e.width parentLo)
    (hi : (⟨e.cap,true⟩ : Cut ℝ).Included parentHi ∨ parentHi.closed=false ∧ OnGrid origin e.width parentHi.endpoint) :
    Shape e origin f := by
  rw [same] at inhabited
  have bounds := NativeWarmKeys.clipped_faces i positive inhabited first lo hi
  exact ⟨⟨i,by rw [same]; rfl⟩,by rw [same]; exact bounds.1,by rw [same]; exact bounds.2⟩

private theorem strict_after {p q : Position} (forward : Ordered p q ∧ p≠q) : ¬Ordered q p :=
  fun back => forward.2 (forward.1.antisymm back)

/-- A selected finite saved proxy passes its physical dispatch, and an
admissible minimum cannot remain hidden above the observer in the warm heap. -/
theorem exact (e : Entry) (good : e.Sound) {base : ℝ} {cut : Cut ℝ} (saved : e.status=.saved base cut)
    (f : Frame) (obs : Position) (atFrame : Encloses f obs e.depth) (side : e.left=f.left)
    (origin : ℝ) (shape : Shape e origin f) (baseOn : OnGrid origin e.width base) (usable : e.first≤e.minimum) :
    e.key≤exactKey obs ↔ f.cut.Admits e.minimum := by
  let l := locate base e.width e.minimum
  let c := f.cell.nominal
  have facts := good.2
  rw [saved] at facts
  obtain ⟨cap,inside,failed,high⟩ := facts
  have low : base≤e.minimum := le_of_not_gt (fun lt => failed (inside (v:=e.minimum) (not_le.mpr lt)))
  obtain ⟨lo,hi,range⟩ := NativeWarmCorrection.locate_correct good.1 low high
  change l≤e.minimum at lo
  change e.minimum<l+e.width at hi
  have inGrid : OnGrid origin e.width l := NativeWarmKeys.located_grid baseOn range
  have savedCut : e.key=exactKey (position e l) := by
    cases which : e.left <;> simp [Entry.key,saved,NativeWarmKeys.corrected,not_lt.mpr cap,position,leftAt,rightAt,l,which]
  rw [savedCut,NativeWarmKeys.exact_le]
  have due : (rightAt e l).Admits e.minimum := (NativeSchedule.meet_iff ..).mpr ⟨not_le.mpr hi,cap⟩
  have nonempty : (rightAt e l).Admits (leftAt e l) := (rightAt e l).downward (max_le lo usable) due
  have window : Windowed (leftAt e l) (rightAt e l) (position e l) := by
    cases which : e.left with
    | true => simp only [position,which,↓reduceIte]; exact Windowed.left nonempty
    | false => simp only [position,which,Bool.false_eq_true,↓reduceIte]; exact Windowed.right nonempty
  have leftFace : f.cell.lower=leftAt e c := shape.lower
  have rightFace : f.cell.rightCut=rightAt e c := shape.upper
  obtain earlier | same | later := lt_trichotomy l c
  · obtain ⟨i,idx⟩ := inGrid
    have gap := NativeWarmKeys.no_interior good.1 i shape.on
    rw [←idx] at gap
    have cross : l+e.width≤c := gap.resolve_left (not_le_of_gt earlier)
    have sep : (rightAt e l).Included (lowerCut f.cell.lower) := by
      rw [leftFace]
      exact (high_bound e l).inc_trans ((NativeSchedule.open_le cross).inc_trans (low_bound e c))
    exact ⟨fun _ => (faces f atFrame).1 (not_le.mpr (lt_of_lt_of_le (hi.trans_le cross) (leftFace ▸ le_max_left ..))),
      fun _ => (window.separated atFrame.inside sep).1⟩
  · rw [same] at due ⊢
    have accepted : f.cell.rightCut.Admits e.minimum := rightFace ▸ due
    cases which : f.left with
    | true =>
      have proj : position e c=lower f.cell e.depth := by simp [position,side,which,lower,leftFace]
      rw [proj]
      exact ⟨fun _ => by simpa [Frame.cut,which,NativeCuts.Slice.admission] using accepted,fun _ => atFrame.early⟩
    | false =>
      have proj : position e c=upper f.cell e.depth := by simp [position,side,which,upper,rightFace]
      rw [proj]
      cases observer : f.matched with
      | true =>
        have eq := (atFrame.matching which).mpr observer
        exact ⟨fun _ => by simpa [Frame.cut,which,observer,NativeCuts.Slice.admission] using accepted,fun _ => eq ▸ atFrame.late⟩
      | false =>
        have no : obs≠upper f.cell e.depth := fun eq => by simpa [observer] using (atFrame.matching which).mp eq
        have missed : ¬f.cut.Admits e.minimum := by
          have start : f.cell.lower≤e.minimum := by rw [leftFace,←same]; exact max_le lo usable
          simp [Frame.cut,which,observer,NativeCuts.Slice.admission,Cut.Admits,start]
        exact ⟨fun win => (no (atFrame.late.antisymm win)).elim,fun admit => (missed admit).elim⟩
  · obtain ⟨i,idx⟩ := shape.on
    have gap := NativeWarmKeys.no_interior good.1 i inGrid
    rw [←idx] at gap
    have cross : c+e.width≤l := gap.resolve_left (not_le_of_gt later)
    have sep : f.cell.rightCut.Included (lowerCut (leftAt e l)) := by
      rw [rightFace]
      exact (high_bound e c).inc_trans ((NativeSchedule.open_le cross).inc_trans (low_bound e l))
    have notYet := strict_after (atFrame.inside.separated window sep)
    have miss : ¬f.cut.Admits e.minimum := fun admit => (sep ((faces f atFrame).2 admit)) (max_le lo usable)
    exact ⟨fun order => (notYet order).elim,fun hit => (miss hit).elim⟩

/-- The physical callback supplies the enclosing order and the group metadata.
The remaining geometric fields record the persistent opening and saved cell. -/
theorem observed (e : Entry) (good : e.Sound) {base : ℝ} {cut : Cut ℝ} (saved : e.status=.saved base cut)
    {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi) (idx : Index g) (p : Spine g)
    (serial : Nat) (business : σ) {v : Visit g} (fired : v∈(NativeCutPatches.run plan idx serial business).2)
    (x : Site g) (a : NativeGroupCuts.Group g) (registered : NativeGroupCuts.hanging p x=some a)
    {f : Frame} (seen : NativeWarmStackPositions.focus p x v.path=some f) (depth : e.depth=p.position x)
    (side : e.left=NativeWarmHook.side a) (origin : ℝ) (shape : Shape e origin f)
    (baseOn : OnGrid origin e.width base) (usable : e.first≤e.minimum) :
    e.key≤exactKey (projected p v) ↔ (a.dispatch v.path).Admits e.minimum := by
  obtain ⟨dispatch,which,_⟩ := NativeWarmStackPositions.dispatch p x v.path registered seen
  rw [dispatch]
  have within_ := NativeWarmStackPositions.observed plan idx p serial business fired x seen
  exact exact e good saved f _ (depth.symm ▸ within_) (side.trans which) origin shape baseOn usable

end UndirectedSSSP.NativeSavedStack
