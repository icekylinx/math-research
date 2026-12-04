import NativePassiveForest

/-! Real front identifiers distinguish the original containers. Two lifted
rear requests in that same container enter one actual virtual bank. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativePassiveContainers
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position site extreme)
open NativeLaneAnchors (tree point lift)
open NativeScopedPlacements (anchor lefts rights)
open NativePassiveFrames (assemble)
open AffordablePlacement (Container front span)
open MarkTree (Site)
open ProxyCalendar.ObservedForest (barrier)

theorem front_injective {t : ClockTree} {c d : Container t} (eq : front c=front d) : c=d := by
  induction t with
  | vertex => cases c; cases d; rfl
  | join l w r il ir =>
    cases c with
    | here =>
      cases d <;> simp only [front] at eq <;> first | rfl | omega
    | left c =>
      cases d with
      | here => simp only [front] at eq; omega
      | left d => exact congrArg Container.left (il (by simpa only [front,Nat.add_right_cancel_iff] using eq))
      | right d => have h := AffordablePlacement.slots c; simp only [front] at eq; omega
    | right c =>
      cases d with
      | here => simp only [front] at eq; omega
      | left d => have h := AffordablePlacement.slots d; simp only [front] at eq; omega
      | right d => apply congrArg Container.right; apply ir; simp only [front] at eq; omega

private theorem top (μ : ℝ) (hp : 0<μ) (t : ClockTree) (virt : Site t → Bool) (xs : List (Position t))
    (x y : Site t) (virtual : virt x=true) :
    barrier (site (assemble μ t virt xs) (.last x)) (site (assemble μ t virt xs) (.last y))≤
      (if virt y then μ else 0) := by
  cases t with
  | vertex m => change 0≤_; split <;> linarith
  | join l w r =>
    cases hy : virt y with
    | false =>
      exact (NativePassiveGroups.before_real μ w virt _ virtual hy).le
    | true =>
      exact NativePassiveGroups.micro hp w virt _ virtual hy

theorem rear (μ : ℝ) (hp : 0<μ) {t : ClockTree} (ν : ℝ) (virt : Site (tree ν t) → Bool)
    (xs : List (Position (tree ν t))) (c : Container t) (x y : Site t)
    (hx : c.Holds x) (hy : c.Holds y) (i j : Fin 16) (virtual : virt (point ν x i)=true) :
    barrier (site (assemble μ _ virt xs) (lift ν (extreme false c x hx) i))
      (site (assemble μ _ virt xs) (lift ν (extreme false c y hy) j))≤
      (if virt (point ν y j) then μ else 0) := by
  induction c generalizing ν with
  | here => exact top μ hp _ _ _ _ _ virtual
  | @left l w r c ih =>
    cases x with
    | right => exact False.elim hx
    | left x =>
      cases y with
      | right => exact False.elim hy
      | left y => exact ih (min ν w) (fun x => virt (.left x)) (xs.filterMap lefts) x y hx hy virtual
  | @right l w r c ih =>
    cases x with
    | left => exact False.elim hx
    | right x =>
      cases y with
      | left => exact False.elim hy
      | right y => exact ih (min ν w) (fun x => virt (.right x)) (xs.filterMap rights) x y hx hy virtual

end UndirectedSSSP.NativePassiveContainers
