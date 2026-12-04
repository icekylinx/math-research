import NativeLaneAnchors

/-! A physical memory-lane bank has an actual DFS rank in the finished
tree. On the unsplit body/tree geometry, that same rank resolves ties
between ports placed in the same first or last group. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeLaneGeometry
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position site)
open NativeLaneAnchors (tree lift)
open NativeScopedPlacements (anchor)
open CompleteNativeGrid (PositiveWidths)
open OrderedCuts (rank Hierarchy Below)
open AffordablePlacement (Container Address joiningUnit movedBarrier)
open ProxyCalendar.ObservedForest (barrier)
open NativeFiberRefinement (packet)
open BarrierOrder (unit)

variable {t : ClockTree} {ν : ℝ}

abbrev physical (f : Frame (tree ν t)) (p : Position t) (i : Fin 16) := site f (lift ν p i)

def address (f : Frame (tree ν t)) (p : Position t) (i : Fin 16) : Address t :=
  ⟨p.container,p.tick,rank (physical f p i),p.bounds⟩

private theorem packet_below (ν : ℝ) (d : Nat) : Below ν (packet ν d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨le_rfl,ih,ih⟩

private theorem unit_cap {t : ClockTree} (nn : 0≤ν) (safe : Below ν t) (a b : Container t) : joiningUnit a b≤ν := by
  induction t with
  | vertex => cases a; cases b; exact nn
  | join l w r il ir =>
    cases a <;> cases b <;> first | exact safe.1 | exact il safe.2.1 _ _ | exact ir safe.2.2 _ _

theorem capped (nn : 0<ν) (widths : PositiveWidths t) (p q : Position t) (i j : Fin 16) :
    joiningUnit (lift ν p i).container (lift ν q j).container≤max (joiningUnit p.container q.container) ν := by
  induction t generalizing ν with
  | vertex m =>
    exact (unit_cap nn.le (packet_below ν 4) _ _).trans (le_max_right _ _)
  | join l w r il ir =>
    cases p <;> cases q <;> first
      | exact le_max_left _ _
      | exact (il (lt_min nn widths.1) widths.2.1 _ _).trans (max_le_max le_rfl (min_le_left ..))
      | exact (ir (lt_min nn widths.1) widths.2.2 _ _).trans (max_le_max le_rfl (min_le_left ..))

theorem forward (f : Frame (tree ν t)) (nn : 0<ν) (widths : PositiveWidths t)
    (p q : Position t) (i j : Fin 16) (prior : (address f p i).Before (address f q j)) :
    barrier (physical f p i) (physical f q j)≤0 := by
  apply (NativeOldRegistration.localTest_barrier (fee := 0) le_rfl _ _).mp
  apply (NativeOldRegistration.localTest_exact ..).mpr
  rcases prior with strict | ⟨_,ties⟩
  · exact NativePhysicalExtremes.strict_order f _ _ 0 (NativeLaneAnchors.prior ν p q i j strict)
  · exact (NativeFiberRefinement.zero_iff _ (f.positive (NativeLaneAnchors.positive t nn widths)) _ _).mpr ties

private theorem unit_nonnegative (widths : PositiveWidths t) (a b : Container t) : 0≤joiningUnit a b := by
  induction t with
  | vertex => cases a; cases b; exact le_rfl
  | join l w r il ir =>
    cases a <;> cases b <;> first | exact widths.1.le | exact il widths.2.1 _ _ | exact ir widths.2.2 _ _

private theorem paid (f : Frame (tree ν t)) (shape : Hierarchy t) (p q : Position t)
    (i j : Fin 16) (fee : ℝ) (nn : 0≤fee) (safe : joiningUnit (lift ν p i).container (lift ν q j).container≤fee) :
    barrier (physical f p i) (physical f q j)≤fee :=
  (NativeOldRegistration.localTest_barrier nn _ _).mp ((NativeOldRegistration.localTest_exact ..).mpr
    (NativePhysicalExtremes.unit_paid f (NativeLaneAnchors.ordered t ν shape) _ _ fee safe))

/-- Distinct original endpoints have exactly their inherited price
budget, even when their working delay vanishes. -/
theorem distinct (f : Frame (tree ν t)) (nn : 0<ν) (widths : PositiveWidths t) (shape : Hierarchy t)
    (p q : Position t) (i j : Fin 16) (apart : anchor p≠anchor q) :
    barrier (physical f p i) (physical f q j)≤movedBarrier (address f p i) (address f q j) := by
  unfold movedBarrier
  split
  · exact forward f nn widths p q i j (by assumption)
  · exact paid f shape p q i j _ (unit_nonnegative widths p.container q.container)
      (NativeLaneAnchors.inherited ν p q i j apart).le

/-- Receipts and sentinels may share one original J anchor. The single
new packet unit bounds the additional barrier between their physical
banks for any placement of the two ports. -/
theorem all (f : Frame (tree ν t)) (nn : 0<ν) (widths : PositiveWidths t) (shape : Hierarchy t)
    (p q : Position t) (i j : Fin 16) :
    barrier (physical f p i) (physical f q j)≤max (movedBarrier (address f p i) (address f q j)) ν := by
  unfold movedBarrier
  split
  · exact (forward f nn widths p q i j (by assumption)).trans (le_max_left ..)
  · exact paid f shape p q i j _ (nn.le.trans (le_max_right ..)) (capped nn widths p q i j)

end UndirectedSSSP.NativeLaneGeometry
