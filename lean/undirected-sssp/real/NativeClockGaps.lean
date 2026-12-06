import NativeClockPhysical
import NativeCalibratedWindows

/-! Administrative offers between consecutive representatives. Each gap
carries an addressable route of actual input edges, with its exact horizontal
length and a separately certified vertical displacement. Shared paths can
be concatenated or traversed backwards without copying their underlying
edges. Prices change the native key register of the receiving handle. -/

noncomputable section
namespace UndirectedSSSP.NativeClockGaps

open scoped NNReal
open OriginalOutput (Graph Incident OriginalWalk IsDistance)
open NativeClockMachine (Frame)
open NativePhysicalCalendar (State)
open NativeLocalCursor (Grid)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

inductive Route (G : Graph V ℝ≥0 I) : V → V → ℝ≥0 → Type _ where
  | point (v : V) : Route G v v 0
  | edge (id : I) {a b : V} (price : ℝ≥0) (incidence : Incident G id a price b) : Route G a b price
  | join {a b c : V} {x y : ℝ≥0} (left : Route G a b x) (right : Route G b c y) : Route G a c (x+y)
  | back {a b : V} {x : ℝ≥0} (out : Route G a b x) : Route G b a x

private theorem reverse {G : Graph V ℝ≥0 I} {a b : V} {z : ℝ≥0} (path : OriginalWalk G a b z) :
    OriginalWalk G b a z := by
  induction path with
  | nil => exact .nil
  | @snoc x y prior w id _ e _ ih =>
    have hop : OriginalWalk G y x w := by
      simpa only [Hardening.Length.zero_add] using OriginalOutput.Walk.snoc .nil e.reverse trivial
    simpa only [add_comm w prior] using hop.append ih

theorem Route.walk {G : Graph V ℝ≥0 I} {a b : V} {z : ℝ≥0} (path : Route G a b z) : OriginalWalk G a b z := by
  induction path with
  | point => exact .nil
  | edge id price edge => simpa only [Hardening.Length.zero_add] using OriginalOutput.Walk.snoc .nil edge trivial
  | join _ _ ih rh => exact ih.append rh
  | back _ ih => exact reverse ih

structure Anchors (A V : Type*) where
  site : A → V
  offset : A → ℝ

def Anchors.time (points : Anchors A V) (dist : V → ℝ≥0) (a : A) :=
  (dist (points.site a):ℝ)+points.offset a

structure Leg (G : Graph V ℝ≥0 I) (points : Anchors A V) (a b : A) where
  horizontal : ℝ≥0
  path : Route G (points.site a) (points.site b) horizontal
  vertical : ℝ≥0
  shift : |points.offset b-points.offset a|≤(vertical:ℝ)

def Leg.cost {G : Graph V ℝ≥0 I} {points : Anchors A V} {a b : A} (leg : Leg G points a b) :=
  (leg.horizontal:ℝ)+(leg.vertical:ℝ)

def Leg.back {G : Graph V ℝ≥0 I} {points : Anchors A V} {a b : A} (leg : Leg G points a b) : Leg G points b a :=
  ⟨leg.horizontal,leg.path.back,leg.vertical,by rw [abs_sub_comm];exact leg.shift⟩

theorem Leg.transport {G : Graph V ℝ≥0 I} {points : Anchors A V} {a b : A} (leg : Leg G points a b)
    (src : V) (dist : V → ℝ≥0) (metric : ∀v,IsDistance G src v (dist v)) :
    points.time dist b≤points.time dist a+leg.cost := by
  have feasible := (metric _).2 _ ((metric _).1.append leg.path.walk)
  have length : (dist (points.site b):ℝ) ≤ (dist (points.site a):ℝ)+(leg.horizontal:ℝ) := by exact_mod_cast feasible
  have rise := (le_abs_self (points.offset b-points.offset a)).trans leg.shift
  unfold Anchors.time Leg.cost
  linarith

/-- Compute the registered quote from the actual current nominal boundary,
the activated child's first price and the adjacent route cost. -/
def quote {w : ℝ} (f : Frame w) (first reserve cost : ℝ) :=
  max (f.nominal+w) (first+reserve+cost)

theorem priced {G : Graph V ℝ≥0 I} {points : Anchors A V} {a i j : A} (inside : Leg G points a i)
    (gap : Leg G points i j) (src : V) (dist : V → ℝ≥0) (metric : ∀v,IsDistance G src v (dist v))
    {w : ℝ} (f : Frame w) (z span : ℝ) (offered : points.time dist a≤z) (fits : inside.cost≤span) :
    points.time dist j≤quote f z span gap.cost ∧ f.nominal+w≤quote f z span gap.cost := by
  have before := inside.transport src dist metric
  have after := gap.transport src dist metric
  exact ⟨(by linarith : points.time dist j≤z+span+gap.cost).trans (le_max_right ..),le_max_left ..⟩

/-- Apply the administrative decrease to its real handle. The machine's
existing frontier floor remains visible in the exact update formula. -/
def install [DecidableEq A] {full : MarkTree.Tree ℝ} (state : State A T full) (target : A) {w : ℝ}
    (f : Frame w) (z span cost : ℝ) : State A T full :=
  {state with machine := WindowExhaustion.update state.machine ⟨target,z+span+cost,f.nominal+w⟩}

theorem installed [DecidableEq A] {full : MarkTree.Tree ℝ} (s : State A T full) (target : A) {w : ℝ}
    (f : Frame w) (z span cost : ℝ) (frontier : s.machine.reached target≤f.nominal+w) :
    let out := install s target f z span cost
    out.machine.key target=min (s.machine.key target) (quote f z span cost) ∧
      (∀ a,a≠target → out.machine.key a=s.machine.key a) ∧
      out.book=s.book ∧ out.samples=s.samples ∧ out.machine.finished=s.machine.finished := by
  have low : s.machine.reached target≤quote f z span cost := frontier.trans (le_max_left ..)
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · simpa only [install,WindowExhaustion.update,ite_true,quote] using congrArg (min (s.machine.key target)) (max_eq_right low)
  · intro a different
    simp [install,WindowExhaustion.update,different]

/-- The lifetime charged for the new range starts at the immediately
following parent boundary. The real route occurs once in this bound. -/
theorem bridge_credit {G : Graph V ℝ≥0 I} {points : Anchors A V} {i j : A} (gap : Leg G points i j)
    {w : ℝ} (f : Frame w) {z span : ℝ} (inside : f.slice.Contains z) (nonnegative : 0≤span) :
    let b := f.nominal+w
    let g : Grid := ⟨w,f.positive,quote f z span gap.cost⟩
    (NativeLocalCursor.credit g (some b):ℝ)*w ≤ span+gap.cost+2*w := by
  have left := ((NativeLocalCursor.cell_exact f.active f.nominal f.lo f.hi z).mp inside).2.1
  change z<f.nominal+w at left
  have pos : 0≤gap.cost := add_nonneg gap.horizontal.coe_nonneg gap.vertical.coe_nonneg
  let g : Grid := ⟨w,f.positive,quote f z span gap.cost⟩
  have cap : f.nominal+w≤g.cap := le_max_left ..
  have upper : g.cap≤f.nominal+w+span+gap.cost := max_le (by linarith) (by linarith)
  have work := NativeCursorAlignment.credit_width g cap
  change _*w≤g.cap-(f.nominal+w)+2*w at work
  change (NativeLocalCursor.credit g (some (f.nominal+w)):ℝ)*w≤span+gap.cost+2*w
  linarith

end UndirectedSSSP.NativeClockGaps
