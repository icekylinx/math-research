import NativeRegularExtremes
import NativeVirtualTree
import AffordablePlacement

/-! A body/root virtual container may be a proper subcontainer of the
overall execution tree. Place its actual endpoint in that named global
group. Calendar barriers at the physical leaves obey the inherited
front/rear address geometry, including arbitrary order within one group. -/

noncomputable section
set_option maxHeartbeats 1500000
namespace UndirectedSSSP.NativePhysicalExtremes
open NativeRegularExtremes (Frame)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (Hierarchy permits rank)
open CompleteNativeGrid (PositiveWidths)
open AffordablePlacement (Container Address front rear span oldSlot joiningUnit movedBarrier)
open ProxyCalendar.ObservedForest (barrier)

inductive Position : ClockTree → Type
  | original (m : Bool) : Position (.vertex m)
  | first {t : ClockTree} (x : Site t) : Position t
  | last {t : ClockTree} (x : Site t) : Position t
  | left {l r : ClockTree} {w : ℝ} (p : Position l) : Position (.join l w r)
  | right {l r : ClockTree} {w : ℝ} (p : Position r) : Position (.join l w r)

def Position.container : {t : ClockTree} → Position t → Container t
  | _, .original _ | _, .first _ | _, .last _ => .here
  | _, .left p => .left p.container
  | _, .right p => .right p.container

def Position.tick : {t : ClockTree} → Position t → Nat
  | _, .original _ => 1
  | _, .first _ => 0
  | t, .last _ => span t
  | _, .left p => p.tick+1
  | .join l _ _, .right p => p.tick+span l+2

theorem Position.bounds {t : ClockTree} (p : Position t) :
    front p.container≤p.tick ∧ p.tick≤rear p.container := by
  induction p with
  | original => change 0≤1 ∧ 1≤2; decide
  | first x => exact ⟨le_rfl,Nat.zero_le _⟩
  | last x => exact ⟨Nat.zero_le _,le_rfl⟩
  | left p ih => simp only [container,tick,front,rear]; omega
  | right p ih => simp only [container,tick,front,rear]; omega

theorem Position.fits {t : ClockTree} (p : Position t) : p.tick≤span t :=
  p.bounds.2.trans (AffordablePlacement.slots _).2

def site : {t : ClockTree} → (f : Frame t) → Position t → Site f.tree
  | _, .leaf m, _ => .vertex m
  | _, .fork _ first _ _ _, .first x => .left (first.slot x)
  | _, .fork _ _ last _ _, .last x => .right (.right (last.slot x))
  | _, .fork _ _ _ l _, .left p => .right (.left (.left (site l p)))
  | _, .fork _ _ _ _ r, .right p => .right (.left (.right (site r p)))

def address {t : ClockTree} (f : Frame t) (p : Position t) : Address t :=
  ⟨p.container,p.tick,rank (site f p),p.bounds⟩

def fixed : {t : ClockTree} → Site t → Position t
  | _, .vertex m => .original m
  | _, .left x => .left (fixed x)
  | _, .right x => .right (fixed x)

def extreme (isFront : Bool) : {t : ClockTree} → (c : Container t) → (x : Site t) → c.Holds x → Position t
  | _, .here, x, _ => if isFront then .first x else .last x
  | _, .left c, .left x, h => .left (extreme isFront c x h)
  | _, .left _, .right _, h => False.elim h
  | _, .right _, .left _, h => False.elim h
  | _, .right c, .right x, h => .right (extreme isFront c x h)

theorem extreme_coords {t : ClockTree} (v : Bool) (c : Container t) (x : Site t) (h : c.Holds x) :
    (extreme v c x h).container=c ∧ (extreme v c x h).tick=if v then front c else rear c := by
  induction c with
  | here => cases v <;> exact ⟨rfl,rfl⟩
  | left c ih =>
    cases x with
    | left x =>
      obtain ⟨same,atTick⟩ := ih x h
      exact ⟨congrArg Container.left same,by cases v <;> simp_all [extreme,Position.tick,front,rear]⟩
    | right x => exact False.elim h
  | right c ih =>
    cases x with
    | left x => exact False.elim h
    | right x =>
      obtain ⟨same,atTick⟩ := ih x h
      exact ⟨congrArg Container.right same,by cases v <;> simp_all [extreme,Position.tick,front,rear]⟩

theorem fixed_coords {t : ClockTree} (x : Site t) :
    (fixed x).container=Container.leaf x ∧ (fixed x).tick=oldSlot x := by
  induction x with
  | vertex => exact ⟨rfl,rfl⟩
  | left x ih => exact ⟨congrArg Container.left ih.1,congrArg (·+1) ih.2⟩
  | @right l r w x ih => exact ⟨congrArg Container.right ih.1,congrArg (fun i => i+span l+2) ih.2⟩

theorem strict_order {t : ClockTree} (f : Frame t) (p q : Position t) (fee : ℝ) (earlier : p.tick<q.tick) :
    permits fee (site f p) (site f q) := by
  induction f with
  | leaf => trivial
  | fork w first last left right il ir =>
    cases p with
    | first x =>
      cases q with
      | first y => exact False.elim ((lt_irrefl 0) earlier)
      | last _ | left _ | right _ => trivial
    | last x => exact False.elim ((not_lt_of_ge q.fits) earlier)
    | left p =>
      cases q with
      | first y => exact False.elim (Nat.not_lt_zero _ earlier)
      | last _ => trivial
      | left q => exact il p q (Nat.lt_of_succ_lt_succ earlier)
      | right _ => trivial
    | right p =>
      cases q with
      | first y => exact False.elim (Nat.not_lt_zero _ earlier)
      | last _ => trivial
      | left q =>
        have bound := q.fits
        simp only [Position.tick] at earlier
        omega
      | right q =>
        apply ir p q
        simp only [Position.tick] at earlier
        omega

theorem unit_paid {t : ClockTree} (f : Frame t) (shape : Hierarchy t) (p q : Position t) (fee : ℝ)
    (allowed : joiningUnit p.container q.container≤fee) : permits fee (site f p) (site f q) := by
  induction f with
  | leaf => trivial
  | fork w first last left right il ir =>
    have full : w≤fee → ∀ (a b : Position _), permits fee (site (.fork w first last left right) a) (site (.fork w first last left right) b) :=
      fun yes a b => OrderedCuts.permits_below
        (OrderedCuts.below_mono yes _ ((Frame.fork w first last left right).bounded w ⟨le_rfl,shape.1,shape.2.1⟩)) _ _
    cases p <;> cases q <;> first
      | exact full allowed _ _
      | exact il shape.2.2.1 _ _ allowed
      | exact ir shape.2.2.2 _ _ allowed

private theorem unit_nonnegative {t : ClockTree} (positive : PositiveWidths t) (a b : Container t) : 0≤joiningUnit a b := by
  induction t with
  | vertex m => cases a; cases b; exact le_rfl
  | join l w r il ir =>
    cases a <;> cases b <;> first | exact positive.1.le | exact il positive.2.1 _ _ | exact ir positive.2.2 _ _

/-- Every global physical placement of an inherited address pays at
most its old LCA charge. Within one extremal group the actual physical
DFS rank is used to resolve ties. -/
theorem realized {t : ClockTree} (f : Frame t) (shape : Hierarchy t) (positive : PositiveWidths t) (p q : Position t) :
    barrier (site f p) (site f q) ≤ movedBarrier (address f p) (address f q) := by
  unfold movedBarrier
  split
  · rename_i earlier
    apply (NativeOldRegistration.localTest_barrier (fee := 0) le_rfl _ _).mp
    apply (NativeOldRegistration.localTest_exact ..).mpr
    rcases earlier with strictly | ⟨_,rankOrder⟩
    · exact strict_order f p q 0 strictly
    · exact (NativeFiberRefinement.zero_iff _ (f.positive positive) _ _).mpr rankOrder
  · apply (NativeOldRegistration.localTest_barrier (unit_nonnegative positive p.container q.container) _ _).mp
    exact (NativeOldRegistration.localTest_exact ..).mpr (unit_paid f shape p q _ le_rfl)

end UndirectedSSSP.NativePhysicalExtremes
