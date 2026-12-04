import NativeCappedFrontierFloor
import NativeCappedTemporalLayout
import NativeCappedRouteCuts

/-! A full recursive service, including its administrative neighbor
offers, preserves the inherited temporal bound of every exterior
receiver. Ordered siblings inherit the exact corresponding boundary. -/

noncomputable section
namespace UndirectedSSSP.NativeCappedExteriorFloor

open scoped NNReal
open NativeCappedFrontierFloor (Above Respects)
open NativeCappedTemporalLayout (Layout GroupData)
open NativeCappedShape (Own embed Roster)
open NativeCappedKernel (Visitor)
open NativeColdPhysical (State)
open NativeClockPhysical (Path)
open NativeColdProgram (Terminal Program Group Window Saved Loop)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeColdOrder (Service)
open NativeClockMachine (Frame)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeSplitBlocks (Index)
open NativeCuts (Cut)
open MarkTree (Site)
open OriginalOutput (Graph)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {full : MarkTree.Tree ℝ} {h : Nat}
variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h))
variable (name : Site full → Option A) (address : A → Site full) (visit : Visitor A T full h)
variable (law : Respects address visit)

def Exterior (path : Path full t) (address : A → Site full) (a : A) (z : ℝ) :=
  ∀cuts,z≤(path.lift cuts (address a)).endpoint

include law in
omit [DecidableEq A] in
private theorem terminal (p : Terminal t) (win : Window) (path : Path full t) (s : State A T full h) (a : A) (z : ℝ)
    (prior : Above a z s) (ext : Exterior path address a z) :
    Above a z (NativeCappedKernel.terminal visit p win path s).1 := by
  cases p with
  | quiet => exact prior
  | leaf b => exact law a z _ _ _ _ prior (ext _)

theorem frames (gaps : Children G pts m) (d : Directory h m) (services : (f : Frame w) → Service A T full h m M)
    (a : A) (z : ℝ) (foreign : ∀i,gaps.anchor.get i≠a)
    (local_ : ∀f,NativeColdPreserve.Visits (Above a z) (services f)) (fs : List (Frame w)) (s : Loop A T full h m M)
    (prior : Above a z s.physical) : Above a z (NativeCappedProgram.frames slots leaders gaps d services fs s).physical := by
  induction fs generalizing s with
  | nil => exact prior
  | cons f fs ih =>
    apply ih
    exact NativeCappedSweep.preserved (NativeColdForce.step slots leaders gaps d f) d (services f) (Above a z)
      (fun r bits state old => NativeCappedFrontierFloor.step slots gaps d f a z leaders r bits state old (fun i same => (foreign i same).elim))
      (local_ f) s.items ⟨s.physical,s.opened,[],0,0,0,0⟩ prior

include law in
theorem run (k : Nat) {t} (p : Program G pts h k t) (win : Window) (path : Path full t) (mem : Saved k p)
    (s : State A T full h) (a : A) (z : ℝ) (layout : Layout slots k p (name ∘ path.embed))
    (outside : ¬Own (name ∘ path.embed) a) (ext : Exterior path address a z) (prior : Above a z s) :
    Above a z (NativeCappedKernel.run slots leaders visit k p win path mem s).1 := by
  induction k generalizing t win s with
  | zero => exact terminal address visit law p win path s a z prior ext
  | succ k ih =>
    cases p with
    | inl p => exact terminal address visit law p win path s a z prior ext
    | inr g =>
      rw [NativeCappedKernel.run]
      apply frames slots leaders
      · intro i eq;obtain ⟨x,named⟩ := layout.1.anchor i
        exact outside ⟨embed (g.route i) x,eq ▸ named⟩
      · intro f _ cache state before
        let child := NativeColdTerminal.descend f (g.route cache.1) path
        have ids : name ∘ child.embed=(name ∘ path.embed) ∘ embed (g.route cache.1) := by
          funext x;rw [Function.comp_apply,NativeCappedShape.embedded]
          rfl
        apply ih _ _ child _ _ (ids ▸ layout.2 cache.1) _ _ before
        · rintro ⟨x,hit⟩;rw [ids] at hit;exact outside ⟨embed (g.route cache.1) x,hit⟩
        · intro cs;rw [NativeCappedRouteCuts.lifted];exact ext _
      · exact prior

variable (inverse : ∀x a,name x=some a → address a=x)
include inverse in
omit [DecidableEq A] in
theorem siblings {t} (g : Group G pts h (Program G pts h k) t) (path : Path full t) (f : Frame g.width)
    (faith : NativeCappedRouteCuts.Faithful path) (roster : Roster slots leaders g (name ∘ path.embed))
    (layout : GroupData slots g (name ∘ path.embed)) (i j : Fin (g.count+1)) (diff : i≠j) (a : A)
    (there : Own ((name ∘ path.embed) ∘ embed (g.route j)) a) (cs : Site (g.target i) → Cut ℝ) :
    (NativeColdTerminal.descend f (g.route i) path).lift cs (address a)=
      if j.val<i.val then f.slice.rightCut else NativeSchedule.lowerCut f.slice.lower := by
  obtain ⟨y,target⟩ := there
  obtain ⟨x,here⟩ := roster.named i
  have eq := inverse _ _ target
  rw [eq]
  have excluded : ¬∃q,embed (g.route i) q=embed (g.route j) y := by
    rintro ⟨q,at_⟩
    exact roster.separated i j diff a ⟨q,by simpa only [Function.comp_apply,at_] using target⟩ ⟨y,target⟩
  by_cases before : j.val<i.val
  · rw [ite_eq_left before]
    exact NativeCappedRouteCuts.earlier f (g.route i) path faith cs excluded x
      (layout.order j i before y x (target ▸ rfl) (here ▸ rfl))
  · rw [ite_eq_right before]
    have after_ : i.val<j.val := lt_of_le_of_ne (Nat.le_of_not_gt before) (fun eq => diff (Fin.ext eq))
    exact NativeCappedRouteCuts.later f (g.route i) path faith cs excluded x
      (layout.order i j after_ x y (here ▸ rfl) (target ▸ rfl))

end UndirectedSSSP.NativeCappedExteriorFloor
