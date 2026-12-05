import NativePromotedMemoryPlan
import NativeLaneVirtual

/-! Operation order after lifting sparse-body requests to the highest
physical host at the selected unit. Disjoint virtual clusters stay
ordered, and comparable clusters either coincide or remain strictly
nested. Paid moves use the original anchor distance and the two actual
budgets through the physical sixteen-lane frames. -/
noncomputable section
namespace UndirectedSSSP.NativePromotedBodyOrder
open NativeCappedForest (ClockTree)
open NativeVirtualTree (View)
open NativePromotedBodyTargets (host visible anchored retained lookup)
open NativePlateauHosts (promote)
open AffordablePlacement (Container highest front rear oldSlot)
open BarrierOrder (HeightOrdered)
open ProxyCalendar.ObservedForest (barrier)
open MarkTree (Site)
variable {t : ClockTree}

private theorem height_nested (ord : HeightOrdered t) (c d : Container t) (inside : c.Nested d) :
    c.height≤d.height := by
  induction d with
  | here => exact c.height_le ord
  | left d ih =>
    cases c <;> first | exact ih ord.2.2.1 _ inside | contradiction
  | right d ih =>
    cases c <;> first | exact ih ord.2.2.2 _ inside | contradiction

private theorem lift_nested (ord : HeightOrdered t) (c d : Container t) (inside : c.Nested d) :
    (promote c).Nested (promote d) := by
  induction d with
  | here => cases promote c <;> trivial
  | @left l w r d ih =>
    cases c with
    | left c =>
      rw [promote,promote]
      by_cases up : w=d.height
      · rw [ite_eq_left up]; split <;> trivial
      · have small := height_nested ord.2.2.1 c d inside
        have upper := (d.height_le ord.2.2.1).trans ord.1
        have low : w≠c.height := fun h => up (by linarith)
        rw [ite_eq_right low,ite_eq_right up]
        exact ih ord.2.2.1 _ inside
    | here | right => contradiction
  | @right l w r d ih =>
    cases c with
    | right c =>
      rw [promote,promote]
      by_cases up : w=d.height
      · rw [ite_eq_left up]; split <;> trivial
      · have small := height_nested ord.2.2.2 c d inside
        have upper := (d.height_le ord.2.2.2).trans ord.2.1
        have low : w≠c.height := fun h => up (by linarith)
        rw [ite_eq_right low,ite_eq_right up]
        exact ih ord.2.2.2 _ inside
    | here | left => contradiction

private theorem down (c d : Container t) (x : Site t) (old : c.Holds x) (inside : c.Nested d) : d.Holds x := by
  induction d with
  | here => trivial
  | left d ih =>
    cases c <;> cases x <;> first | exact ih _ _ old inside | contradiction
  | right d ih =>
    cases c <;> cases x <;> first | exact ih _ _ old inside | contradiction

variable (v : View t) (ord : HeightOrdered t) (x y : Site v.tree) (a b : ℝ)

include ord

private theorem disjoint (ha : 0≤a) (hb : 0≤b)
    (gap : rear (highest a x)<front (highest b y)) :
    rear (host v a x)<front (host v b y) := by
  let c := highest a x
  let d := highest b y
  have cx : c.Holds x := AffordablePlacement.highest_holds a x
  have dy : d.Holds y := AffordablePlacement.highest_holds b y
  have outside (z : Site v.tree) (inc : c.Holds z) (ind : d.Holds z) : False := by
    have left := AffordablePlacement.old_between inc
    have right := AffordablePlacement.old_between ind
    change rear c<front d at gap
    omega
  have old : rear (v.node c)<front (v.node d) := by
    rw [←v.slot_rear,←v.slot_front]
    exact v.slot_increases _ _ gap ((AffordablePlacement.slots d).1.le.trans (AffordablePlacement.slots d).2)
  rcases AffordablePlacement.laminar (host v a x) (host v b y) with sub|sub|forward|back
  · exact (outside x cx ((visible v ord b hb y x).mp (down _ _ _ (anchored v a x) sub))).elim
  · exact (outside y ((visible v ord a ha x y).mp (down _ _ _ (anchored v b y) sub)) dy).elim
  · exact forward
  · have left := AffordablePlacement.old_between ((v.holds c x).mpr cx)
    have right := AffordablePlacement.old_between ((v.holds d y).mpr dy)
    have l := AffordablePlacement.old_between (anchored v a x)
    have r := AffordablePlacement.old_between (anchored v b y)
    omega

theorem passive (ha : 0≤a) (ab : a≤b) (legal : barrier (v.site x) (v.site y)≤b) :
    host v a x=host v b y ∨ rear (host v a x)<rear (host v b y) := by
  rw [v.barrier_eq] at legal
  rcases AffordablePlacement.passive_layout x y ab legal with same|sub|gap
  · exact Or.inl (congrArg (fun c => promote (v.node c)) same)
  · by_cases same : host v a x=host v b y
    · exact Or.inl same
    · exact Or.inr (AffordablePlacement.nested_strict (lift_nested ord _ _ ((v.nested _ _).mpr sub)) same).2
  · exact Or.inr ((disjoint v ord x y a b ha (ha.trans ab) gap).trans (AffordablePlacement.slots _).1)

theorem active (hb : 0≤b) (ba : b≤a) (legal : barrier (v.site x) (v.site y)≤a) :
    host v a x=host v b y ∨ front (host v a x)<front (host v b y) := by
  rw [v.barrier_eq] at legal
  rcases AffordablePlacement.active_layout x y ba legal with same|sub|gap
  · exact Or.inl (congrArg (fun c => promote (v.node c)) same)
  · by_cases same : host v a x=host v b y
    · exact Or.inl same
    · exact Or.inr (AffordablePlacement.nested_strict (lift_nested ord _ _ ((v.nested _ _).mpr sub)) (Ne.symm same)).1
  · exact Or.inr ((AffordablePlacement.slots _).1.trans (disjoint v ord x y a b (hb.trans ba) hb gap))

section Physical
open NativeRegularExtremes (Frame)
open NativeLaneGeometry (physical address)
variable {ν : ℝ} (f : Frame (NativeLaneAnchors.tree ν t)) (positive : 0<ν)
  (widths : CompleteNativeGrid.PositiveWidths t) (ordered : OrderedCuts.Hierarchy t)
  (X : IndexedAffordablePlacement.Cache x) (Y : IndexedAffordablePlacement.Cache y) (i j : Fin 16)

private theorem issued_tick (y : Site v.tree) (a : ℝ) (first : Bool) (c : IndexedAffordablePlacement.Cache y) :
    (lookup v ord y a first c).tick=if first then front (host v a y) else rear (host v a y) := by
  unfold lookup
  rw [(NativePhysicalExtremes.extreme_coords ..).2,IndexedAffordablePlacement.read_highest c (v.ordered ord).1]
  rfl

include positive widths in
theorem passive_free (ha : 0≤a) (ab : a≤b) (legal : barrier (v.site x) (v.site y)≤b)
    (apart : host v a x≠host v b y) :
    barrier (physical f (lookup v ord x a false X) i) (physical f (lookup v ord y b false Y) j)≤0 := by
  apply NativeLaneGeometry.forward f positive widths _ _ i j
  apply Or.inl
  change (lookup v ord x a false X).tick<(lookup v ord y b false Y).tick
  rw [issued_tick,issued_tick]
  exact (passive v ord x y a b ha ab legal).resolve_left apart

include positive widths in
theorem active_free (hb : 0≤b) (ba : b≤a) (legal : barrier (v.site x) (v.site y)≤a)
    (apart : host v a x≠host v b y) :
    barrier (physical f (lookup v ord x a true X) i) (physical f (lookup v ord y b true Y) j)≤0 := by
  apply NativeLaneGeometry.forward f positive widths _ _ i j
  apply Or.inl
  change (lookup v ord x a true X).tick<(lookup v ord y b true Y).tick
  rw [issued_tick,issued_tick]
  exact (active v ord x y a b hb ba legal).resolve_left apart

include positive widths in
theorem terminal (hb : 0≤b) (ba : b≤a) (legal : barrier (v.site x) (v.site y)≤a)
    (apart : host v a x≠host v b y) (realBudget : ℝ) :
    barrier (physical f (lookup v ord x a true X) i) (physical f (lookup v ord y realBudget false Y) j)≤0 := by
  apply NativeLaneGeometry.forward f positive widths _ _ i j
  apply Or.inl
  change (lookup v ord x a true X).tick<(lookup v ord y realBudget false Y).tick
  rw [issued_tick,issued_tick]
  have before := (active v ord x y a b hb ba legal).resolve_left apart
  have goalSite := AffordablePlacement.old_between (anchored v b y)
  have atReal := AffordablePlacement.old_between (anchored v realBudget y)
  exact before.trans (goalSite.1.trans atReal.2)

include positive widths ordered

theorem paid (ha : 0≤a) (hb : 0≤b) (first last : Bool) (different : v.site x≠v.site y) :
    barrier (physical f (lookup v ord x a first X) i) (physical f (lookup v ord y b last Y) j)≤
      max (barrier (v.site x) (v.site y)) (max a b) := by
  let l := lookup v ord x a first X
  let r := lookup v ord y b last Y
  have old : NativeScopedPlacements.anchor l≠NativeScopedPlacements.anchor r := by
    simpa only [l,r,NativePromotedBodyTargets.source] using different
  have direct := NativeLaneGeometry.distinct f positive widths ordered l r i j old
  have left : (address f l i).container.Holds (v.site x) := by
    change (lookup v ord x a first X).container.Holds _
    rw [NativePromotedBodyTargets.container]
    exact anchored ..
  have right : (address f r j).container.Holds (v.site y) := by
    change (lookup v ord y b last Y).container.Holds _
    rw [NativePromotedBodyTargets.container]
    exact anchored ..
  have bound := AffordablePlacement.moved_bound ord _ _ _ _ left right
  have lc : (address f l i).container.height≤a := by
    change (lookup v ord x a first X).container.height≤a
    rw [NativePromotedBodyTargets.container,retained]
    exact AffordablePlacement.highest_fits _ ha _
  have rc : (address f r j).container.height≤b := by
    change (lookup v ord y b last Y).container.height≤b
    rw [NativePromotedBodyTargets.container,retained]
    exact AffordablePlacement.highest_fits _ hb _
  exact direct.trans (bound.trans (max_le_max le_rfl (max_le_max lc rc)))

end Physical
end UndirectedSSSP.NativePromotedBodyOrder
