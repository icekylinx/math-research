import NativeLaneVirtual
import NativeMemoryJobs

/-! Global endpoint bounds for different body/root restrictions, and
the one-sided bound needed by a small host wake or a saturated edge
from the frozen E. Moving a receiving ticket into any affordable rear
group can only improve a fixed sender's incoming test. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeEndpointMotion
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position fixed extreme)
open NativeLaneGeometry (physical address)
open NativeRegularExtremes (Frame)
open NativeScopedPlacements (anchor)
open NativeMemoryTargets (Target target)
open NativeVirtualTree (View)
open AffordablePlacement (Container highest movedBarrier)
open MarkTree (Site)
open NativeLaneAnchors (tree lift point)
open OrderedCuts (rank Hierarchy permits)
open CompleteNativeGrid (PositiveWidths)
open BarrierOrder (HeightOrdered)
open ProxyCalendar.ObservedForest (barrier)
variable {t : ClockTree} {ν : ℝ}

theorem holds (p : Position t) : p.container.Holds (anchor p) := by
  induction p with
  | original | first | last => trivial
  | left p ih | right p ih => exact ih

theorem fixed_height (x : Site t) : (fixed x).container.height=0 := by
  induction x with
  | vertex => rfl
  | left x ih | right x ih => exact ih

theorem searched {v : View t} (order : HeightOrdered t) (y : Site v.tree) (fee : ℝ) (nf : 0≤fee) (front : Bool) :
    (NativeBodyExtremes.lookup v order y fee front (IndexedAffordablePlacement.prepare y)).1.container.height≤fee := by
  let r : AffordablePlacement.Role v.tree := ⟨y,fee,front,0⟩
  let dummy := NativeScopedPlacements.assemble t []
  have atNode := congrArg AffordablePlacement.Address.container
    (NativeBodyExtremes.aligned dummy v order r (IndexedAffordablePlacement.prepare y))
  have chosen : (NativeBodyExtremes.lookup v order y fee front (IndexedAffordablePlacement.prepare y)).1.container =
      v.node (highest fee y) := by
    simpa only [NativePhysicalExtremes.address,NativeBodyExtremes.pos,View.address,
      AffordablePlacement.place_container,NativeBodyExtremes.ranked,r] using atNode
  rw [chosen,v.node_height]
  exact AffordablePlacement.highest_fits fee nf y

theorem target_height (v : Option (View t)) (order : HeightOrdered t) (x : Site t)
    (dir : Option Bool) (fee : ℝ) (nf : 0≤fee) : (target v order x dir fee).position.container.height≤fee := by
  cases v with
  | none => exact (fixed_height x).le.trans nf
  | some v =>
    cases dir with
    | none => exact (fixed_height x).le.trans nf
    | some front =>
      simp only [target]
      split
      · exact (fixed_height x).le.trans nf
      · exact searched order _ fee nf front

def Rear (x : Site t) (p : Position t) : Prop :=
  p=fixed x ∨ ∃ (c : Container t) (h : c.Holds x), p=extreme false c x h

theorem target_rear (v : Option (View t)) (order : HeightOrdered t) (x : Site t) (fee : ℝ) :
    Rear x (target v order x (some false) fee).position := by
  cases v with
  | none => exact Or.inl rfl
  | some v =>
    simp only [target]
    split
    · exact Or.inl rfl
    · rename_i y hit
      obtain rfl := (v.project_exact x y).mp hit
      exact Or.inr ⟨_,_,rfl⟩

theorem target_fixed (v : Option (View t)) (order : HeightOrdered t) (x : Site t) (fee : ℝ) :
    (target v order x none fee).position=fixed x := by cases v <;> rfl

/-- Different bodies may select unrelated virtual views. An original
positive edge still pays only its first-adjusted LCA and the heights
of the two *actual* endpoint containers. -/
theorem across (f : Frame (tree ν t)) (np : 0<ν) (widths : PositiveWidths t) (shape : Hierarchy t)
    (x y : Position t) (i j : Fin 16) (apart : anchor x≠anchor y) :
    barrier (physical f x i) (physical f y j)≤max (barrier (anchor x) (anchor y)) (max x.container.height y.container.height) :=
  (NativeLaneGeometry.distinct f np widths shape x y i j apart).trans
    (AffordablePlacement.moved_bound (NativeBodyExtremes.ordered shape widths) _ _ (address f x i) (address f y j) (holds x) (holds y))

theorem fixed_lift (ν : ℝ) (x : Site t) (i : Fin 16) : lift ν (fixed x) i=fixed (point ν x i) := by
  induction x generalizing ν with
  | vertex => rfl
  | left x ih => exact congrArg Position.left (ih _)
  | right x ih => exact congrArg Position.right (ih _)

theorem fixed_site (f : Frame t) (x : Site t) :
    NativePhysicalExtremes.site f (fixed x)=NativeExtremeAnchors.anchor f x := by
  induction f with
  | leaf => cases x; rfl
  | fork _ _ _ l r il ir =>
    cases x with
    | left x => exact congrArg (fun u => Site.right (Site.left (Site.left u))) (il x)
    | right x => exact congrArg (fun u => Site.right (Site.left (Site.right u))) (ir x)

theorem fixed_test (f : Frame (tree ν t)) (fee : ℝ) (x y : Site t) (i j : Fin 16) (apart : x≠y) :
    NativeOldRegistration.localTest fee (physical f (fixed x) i) (physical f (fixed y) j)=
      NativeOldRegistration.localTest fee x y := by
  simp only [physical,fixed_lift,fixed_site,NativeExtremeAnchors.local_exact]
  exact NativeLaneAnchors.different_test ν fee x y apart i j

theorem head_after (f : Frame (tree ν t)) (np : 0<ν) (widths : PositiveWidths t)
    (y : Site t) (p : Position t) (j : Fin 16) (later : Rear y p) :
    rank (physical f (fixed y) j)≤rank (physical f p j) := by
  rcases later with rfl | ⟨c,h,rfl⟩
  · exact le_rfl
  · have old := (NativePhysicalExtremes.fixed_coords y).2
    have later := (NativePhysicalExtremes.extreme_coords false c y h).2
    have before : (fixed y).tick<(extreme false c y h).tick := by
      simpa only [old,later,Bool.false_eq_true,ite_false] using (AffordablePlacement.old_between h).2
    exact (NativeFiberRefinement.zero_iff _ (f.positive (NativeLaneAnchors.positive t np widths)) _ _).mp
      (NativePhysicalExtremes.strict_order f _ _ 0 (NativeLaneAnchors.prior ν _ _ j j before))

/-- This comparison is exact at a saturated working delay of zero.
Neither the H nor the I receipt must pay its own memory radius. -/
theorem fixed_rear (f : Frame (tree ν t)) (np : 0<ν) (widths : PositiveWidths t) (shape : Hierarchy t)
    (fee : ℝ) (x y : Site t) (i j : Fin 16) (apart : x≠y) (p : Position t) (later : Rear y p)
    (accepted : NativeOldRegistration.localTest fee x y=true) :
    NativeOldRegistration.localTest fee (physical f (fixed x) i) (physical f p j)=true := by
  let ordered := f.ordered (NativeLaneAnchors.ordered t ν shape)
  have old := (fixed_test f fee x y i j apart).trans accepted
  apply (NativeOldRegistration.localTest_exact ..).mpr
  apply (OrderedCuts.permits_iff ordered _ _).mpr
  exact (((OrderedCuts.permits_iff ordered _ _).mp ((NativeOldRegistration.localTest_exact ..).mp old))).trans
    (OrderedCuts.block_mono _ _ _ (head_after f np widths y p j later))

end UndirectedSSSP.NativeEndpointMotion
