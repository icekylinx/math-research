import NativeCalendarCoverage

/-! Complete visits for the actual clipped native grid and its layout compiler. -/

noncomputable section

namespace UndirectedSSSP.CompleteNativeGrid

open NativeCuts (Cut Clock Slice)
open NativeSchedule (Plan Layout Window lowerCut clipped meet meet_iff scanGrid compile)
open NativeCalendarCoverage (Sweep)

local instance : Clock ℝ := ProxyCalendar.realClock

private theorem cuts_equal {a b : Cut ℝ} (ab : a.Included b) (ba : b.Included a) :
    a = b := by
  have same := (ProxyCalendar.endpoint_mono ab).antisymm (ProxyCalendar.endpoint_mono ba)
  cases a with
  | mk p left =>
    cases b with
    | mk q right =>
      change p = q at same
      subst q
      cases left <;> cases right
      · rfl
      · exact (ba (v := p) (by simp [Cut.Admits]) le_rfl).elim
      · exact (ab (v := p) (by simp [Cut.Admits]) le_rfl).elim
      · rfl

private theorem open_lower {lo : ℝ} {hi : Cut ℝ} (bounds : (lowerCut lo).Included hi)
    (notAdmitted : ¬ hi.Admits lo) : hi = lowerCut lo := by
  apply cuts_equal _ bounds
  intro z hz
  change ¬ lo ≤ z
  exact fun above => notAdmitted (hi.downward above hz)

private theorem clip_lower {origin width lo : ℝ} {index : Nat} {hi cap : Cut ℝ}
    (initial : origin + (index : ℝ) * width ≤ lo) :
    (clipped origin width index lo hi cap).lower = lo :=
  max_eq_right initial

private theorem clip_cut {origin width lo : ℝ} {index : Nat} {hi cap : Cut ℝ} {upper : Cut ℝ}
    (equiv : ∀ z, upper.Admits z ↔
      (lowerCut (origin + (index : ℝ) * width + width)).Admits z ∧ hi.Admits z ∧ cap.Admits z) :
    (clipped origin width index lo hi cap).rightCut = upper := by
  apply cuts_equal
  · intro z hz
    exact (equiv z).mpr (by
      simpa only [clipped, meet_iff] using hz)
  · intro z hz
    simpa only [clipped, meet_iff] using (equiv z).mp hz

/-- If both outer caps admit the next nominal boundary, this cell ends at its open grid cut. -/
theorem clip_crosses {origin width lo : ℝ} {index : Nat} {hi cap : Cut ℝ}
    (more : (meet hi cap).Admits (origin + (index : ℝ) * width + width)) :
    (clipped origin width index lo hi cap).rightCut =
      lowerCut (origin + (index : ℝ) * width + width) := by
  apply clip_cut
  intro z
  constructor
  · intro below
    have before := lt_of_not_ge (show ¬ origin + (index : ℝ) * width + width ≤ z from below)
    have rest := (meet_iff hi cap z).mp ((meet hi cap).downward before.le more)
    exact ⟨below,rest⟩
  · exact And.left

private theorem clip_final {origin width lo : ℝ} {index : Nat} {hi cap : Cut ℝ}
    (included : hi.Included cap) (last : ¬ (meet hi cap).Admits (origin + (index : ℝ) * width + width)) :
    (clipped origin width index lo hi cap).rightCut = hi := by
  apply clip_cut
  intro z
  constructor
  · intro admits
    have before : (lowerCut (origin + (index : ℝ) * width + width)).Admits z := by
      intro after
      have boundary := hi.downward after admits
      exact last ((meet_iff ..).mpr ⟨boundary,included boundary⟩)
    exact ⟨before,admits,included admits⟩
  · exact fun h => h.2.1

private theorem sweep_within {σ : Type*} {tree : MarkTree.Tree ℝ} {lo a : ℝ} {hi b : Cut ℝ}
    (lower : a = lo) (upper : b = hi) {inner : Plan σ tree a b}
    (left : (lowerCut lo).Included (lowerCut a)) (right : b.Included hi)
    (sweep : Sweep σ inner) :
    Sweep σ (Plan.within left inner right) := by
  subst a
  subst b
  exact .same left right sweep

private theorem sweep_next {σ : Type*} {tree : MarkTree.Tree ℝ} {lo mid : ℝ} {endFirst hi : Cut ℝ}
    (cut : endFirst = lowerCut mid) {first : Plan σ tree lo endFirst}
    {later : Plan σ tree mid hi} (sep : endFirst.Included (lowerCut mid))
    (before : Sweep σ first) (after : Sweep σ later) :
    Sweep σ (Plan.next first sep later) := by
  subst endFirst
  exact .next before after

private theorem empty_scan {σ : Type*} {tree : MarkTree.Tree ℝ}
    (origin width lo : ℝ) (cap : Cut ℝ)
    (build : ∀ (index : Nat) (a : ℝ),
      let j := clipped origin width index a (lowerCut lo) cap
      (lowerCut j.lower).Included j.rightCut → Plan σ tree j.lower j.rightCut)
    (fuel index : Nat) (bounds : (lowerCut lo).Included (lowerCut lo)) :
    Sweep σ (scanGrid origin width (lowerCut lo) cap build fuel index lo bounds) := by
  induction fuel generalizing index with
  | zero => exact .empty bounds
  | succ fuel ih =>
    rw [scanGrid]
    split
    · rename_i opens
      have reaches := ((meet_iff (lowerCut _) (meet (lowerCut lo) cap) _).mp opens).2
      have admits := ((meet_iff (lowerCut lo) cap _).mp reaches).1
      exact (admits (le_max_right _ _)).elim
    · exact ih (index + 1)

/-- If every visited cell is complete and the finite window brackets its
inherited endpoints, the actual native scan covers that inherited interval.
An inclusive endpoint at a grid boundary is visited in the next cell. -/
theorem scan_sweep {σ : Type*} {tree : MarkTree.Tree ℝ}
    (origin width : ℝ) (hi cap : Cut ℝ)
    (build : ∀ (index : Nat) (lo : ℝ),
      let j := clipped origin width index lo hi cap
      (lowerCut j.lower).Included j.rightCut → Plan σ tree j.lower j.rightCut)
    (cells : ∀ index lo bounds, Sweep σ (build index lo bounds))
    (_positive : 0 < width) (included : hi.Included cap)
    (fuel index : Nat) (lo : ℝ) (bounds : (lowerCut lo).Included hi)
    (start : origin + (index : ℝ) * width ≤ lo)
    (stop : hi.endpoint < origin + ((index + fuel : Nat) : ℝ) * width) :
    Sweep σ (scanGrid origin width hi cap build fuel index lo bounds) := by
  by_cases live : hi.Admits lo
  · induction fuel generalizing index lo with
    | zero =>
      have low : lo ≤ hi.endpoint := NativeSchedule.accepted_le live
      simp only [Nat.add_zero] at stop
      linarith
    | succ fuel ih =>
      let endpoint := origin + (index : ℝ) * width + width
      have step : origin + ((index + 1 : Nat) : ℝ) * width = endpoint := by
        push_cast
        dsimp [endpoint]
        ring
      have stop' : hi.endpoint < origin + (((index + 1) + fuel : Nat) : ℝ) * width := by
        rw [show index + 1 + fuel = index + (fuel + 1) by omega]
        exact stop
      let j := clipped origin width index lo hi cap
      have lower : j.lower = lo := clip_lower start
      rw [scanGrid]
      split
      · rename_i opens
        split
        · rename_i more
          have nextLive := ((meet_iff hi cap endpoint).mp more).1
          have currentSweep := cells index lo (NativeSchedule.openBelow opens)
          have endFirst : j.rightCut = lowerCut endpoint := clip_crosses more
          apply sweep_within lower rfl
          apply sweep_next endFirst _ currentSweep
          exact ih (index + 1) endpoint (NativeSchedule.openBelow nextLive) (le_of_eq step) stop' nextLive
        · rename_i last
          have currentSweep := cells index lo (NativeSchedule.openBelow opens)
          exact sweep_within lower (clip_final included last) _ _ currentSweep
      · rename_i closed
        have stepBefore : endpoint ≤ lo := by
          by_contra! gap
          apply closed
          change j.rightCut.Admits j.lower
          rw [lower]
          exact (meet_iff ..).mpr ⟨not_le.mpr gap, (meet_iff ..).mpr ⟨live,included live⟩⟩
        exact ih (index + 1) lo bounds (step.trans_le stepBefore) stop' live
  · have empty := open_lower bounds live
    subst hi
    exact empty_scan origin width lo cap build fuel index bounds

def PositiveWidths : MarkTree.Tree ℝ → Prop
  | .vertex _ => True
  | .join left width right => 0 < width ∧ PositiveWidths left ∧ PositiveWidths right

/-- Use the existing comparison/addition capacity calculation, reserving a
cell for a closed visit if the cap is exactly at an ordinary grid boundary. -/
def fullWindow (origin : ℝ) (cap : Cut ℝ) (width : ℝ) (positive : 0 < width) : Window :=
  ⟨origin,0,(ArchiveRoot.capacity origin cap.endpoint width positive).val + 1,cap⟩

theorem fullWindow_end (origin : ℝ) (cap : Cut ℝ) (width : ℝ) (positive : 0 < width) :
    cap.endpoint < origin + ((fullWindow origin cap width positive).count : ℝ) * width := by
  have h := (ArchiveRoot.capacity origin cap.endpoint width positive).property
  simp only [fullWindow, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith

/-- A native layout whose nodes share a fixed origin and permanent tagged
cap. Each node calculates the grid length at its own positive width. -/
def uniform {σ : Type*} (origin : ℝ) (cap : Cut ℝ) (work : Bool → NativeSchedule.Action σ) :
    (tree : MarkTree.Tree ℝ) → PositiveWidths tree → Layout σ tree
  | .vertex m, _ => .leaf m (work m)
  | .join left width right, positive =>
    .node width positive.1 (fun _ => some (fullWindow origin cap width positive.1))
      (uniform origin cap work left positive.2.1) (uniform origin cap work right positive.2.2)

/-- The layout compiles to a complete sweep on every inherited tagged
interval contained in its permanent window. -/
theorem uniform_sweep {σ : Type*} (origin : ℝ) (cap : Cut ℝ) (work : Bool → NativeSchedule.Action σ)
    (tree : MarkTree.Tree ℝ) (positive : PositiveWidths tree) (lo : ℝ) (hi : Cut ℝ)
    (bounds : (lowerCut lo).Included hi) (start : origin ≤ lo) (included : hi.Included cap) :
    Sweep σ (compile (uniform origin cap work tree positive) lo hi bounds) := by
  induction tree generalizing lo hi with
  | vertex m => exact .leaf m bounds (work m)
  | join left width right il ir =>
    let frame := fullWindow origin cap width positive.1
    apply Sweep.choose
    intro _
    apply scan_sweep origin width hi cap _ _ positive.1 included frame.count 0 lo bounds
    case start => simpa using start
    case stop => simpa using (ProxyCalendar.endpoint_mono included).trans_lt (fullWindow_end origin cap width positive.1)
    intro index lower valid
    let j := clipped origin width index lower hi cap
    have jStart : origin ≤ j.lower := by
      exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg index) positive.1.le)).trans j.start_le
    have jCap : j.rightCut.Included cap := by
      intro z hz
      exact ((meet_iff hi cap z).mp ((meet_iff (lowerCut _) (meet hi cap) z).mp hz).2).2
    exact .cell j (il positive.2.1 j.lower j.rightCut valid jStart jCap)
      (ir positive.2.2 j.lower j.rightCut valid jStart jCap)

open scoped NNReal
open MarkTree (Site)
open NativePhysicalCalendar (State)
open NativeRootForest (Job)
open ClosedPhysicalRoot (Book)
open PhysicalBusiness (GraphRows)

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- Retain the native root's actual handles and entry keys. Use the least
entry key as the common origin and its closed greatest entry key as the
permanent cap; physical compilation supplies work at each installed leaf. -/
def uniformJob (job : Job A T) (positive : PositiveWidths job.tree) : Job A T :=
  { job with
    layout := fun book =>
      uniform (job.opening book) (job.cap book) (fun _ => ⟨fun _ => none,fun _ state => state⟩)
        job.tree positive }

/-- Every installed handle owned by this real root has a physical sample
issued by the actual native grid. -/
theorem uniform_job_covers (job : Job A T) (positive : PositiveWidths job.tree)
    (rows : GraphRows g point) (book : Book A T)
    (inverse : ∀ site a, job.location.handle site = some a → job.location.address a = site)
    (install : ∀ a, job.handles.Owns a → NativeCalendarCoverage.Installed job.location a) :
    (uniformJob job positive).Covers rows book := by
  apply NativeCalendarCoverage.covers_of_sweep (uniformJob job positive) rows book inverse install
  exact uniform_sweep (job.opening book) (job.cap book) _ job.tree positive
    (job.opening book) (job.cap book) (job.window_bounds book) le_rfl (Cut.inc_refl _)

end UndirectedSSSP.CompleteNativeGrid
