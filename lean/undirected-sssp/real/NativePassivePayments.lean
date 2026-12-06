import NativeRawSelection
import NativeSoftBudgets

/-! Selected raw legs inherit their true physical price formulas from
the compiled jobs. The unchanged, short-reset and long-reset cases
pay the actual typed predecessor barrier used by passive closure. -/

noncomputable section

namespace UndirectedSSSP.NativePassivePayments

open scoped NNReal
open NativeRoles (Address)
open NativeSelectedPaths (Context graph)
open NativeExteriorWriters (cache)
open NativeShortestDependencies (radius)
open NativeSoftBudgets (data)
open NativeSoftDemand (Metric)
open NativeBodyPaths (Leg BodySite)
open ProxyCalendar.ObservedForest (barrier)
open OriginalOutput (Incident IsDistance)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {dist : Fin n → ℝ≥0} {j : Fin g.bodyCount}

abbrev r (g : HardeningPipeline.Geometry es p) (x : Fin n) : ℝ := radius g x
abbrev envelope (g : HardeningPipeline.Geometry es p) (x : Fin n) : ℝ := (data g x).envelope.a.eval

private theorem envelope_pair (g : HardeningPipeline.Geometry es p) {x y : Fin n} {j : Fin g.bodyCount}
    (fromSite : BodySite g j x) (toSite : BodySite g j y) :
    PhysicalPrices.EnvelopePair (r g x) (r g y) (envelope g x) (envelope g y) := by
  have atX := fromSite.2
  have atY := toSite.2
  rw [NativeRoles.table_read] at atX atY
  constructor
  · intro order
    have known := (NativeShellBudgets.body_envelopes_mono_lipschitz g x y j atX atY (by exact_mod_cast order)).1
    exact ⟨known.1,by linarith [known.2]⟩
  · intro order
    have known := (NativeShellBudgets.body_envelopes_mono_lipschitz g y x j atY atX (by exact_mod_cast order)).1
    exact ⟨known.1,by linarith [known.2]⟩

private theorem tight_leg (metric : Metric (s := s) (es := es) dist)
    {x y : Address n} {w : ℝ≥0} (leg : Leg g j x w y) :
    (dist x.site : ℝ) + (w : ℝ) = dist y.site := by
  obtain ⟨d,atX,atY⟩ := leg.2.2.2.2.2
  have before : dist x.site = d := le_antisymm ((metric x.site).2 _ atX.1) (atX.2 _ (metric x.site).1)
  have after : dist y.site = d+w := le_antisymm ((metric y.site).2 _ atY.1) (atY.2 _ (metric y.site).1)
  have equality : dist x.site+w = dist y.site := by rw [before,after]
  exact_mod_cast equality

private theorem radii {x y : Address n} {w : ℝ≥0} (leg : Leg g j x w y) :
    r g x.site ≤ r g y.site+w ∧ r g y.site ≤ r g x.site+w := by
  obtain ⟨_,edge⟩ := leg.2.2.2.2.1
  exact ⟨by exact_mod_cast NativeShortestDependencies.radius_le_of_edge g edge,
    by exact_mod_cast NativeShortestDependencies.radius_le_of_edge g edge.reverse⟩

def price (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0) (bottom : Address n → ℝ) (a : Address n) : ℝ :=
  PhysicalPrices.passive (dist a.site) (r g a.site) (envelope g a.site) (bottom a)

private theorem actual_price (C : Context g) (job : NativeRootForest.Job (Address n) (Address n))
    (bottom : Address n → ℝ) (ports : job.location.ports = NativeRoles.ports g C.placed job.id bottom)
    (dist : Fin n → ℝ≥0) {a : Address n} (soft : a.role ≠ .hard) :
    job.location.ports.adjust a (dist a.site) = price g dist bottom a := by
  rw [ports]
  change NativeRoles.adjusted (cache g) bottom a (dist a.site) = price g dist bottom a
  obtain ⟨v,role⟩ := a
  have equalRadius : r g v = ((cache g).get v).radius := by rw [NativeRoles.table_read]
  unfold price
  change NativeRoles.adjusted (cache g) bottom ⟨v,role⟩ (dist v) =
    PhysicalPrices.passive (dist v) (r g v) (envelope g v) (bottom ⟨v,role⟩)
  rw [equalRadius]
  cases role <;> first | rfl | exact (soft rfl).elim

private theorem price_native (g : HardeningPipeline.Geometry es p) (dist : Fin n → ℝ≥0)
    (bottom : Address n → ℝ) {x y : Address n}
    (band : bottom y = bottom x ∨ bottom y ≤ r g y.site) :
    PhysicalPrices.passive (dist y.site) (r g y.site) (envelope g y.site) (bottom x) ≤ price g dist bottom y := by
  unfold price
  rcases band with same | native
  · rw [same]
  · unfold PhysicalPrices.passive
    rw [PhysicalPrices.native_debt native]
    linarith [PhysicalPrices.debt_nonneg (bottom x) (r g y.site)]

theorem same_price (metric : Metric (s := s) (es := es) dist) {x y : Address n} {w : ℝ≥0}
    (leg : Leg g j x w y) (bottom : Address n → ℝ) (band : bottom y = bottom x ∨ bottom y ≤ r g y.site)
    (gap : ℝ) (paid : gap ≤ 13 * ((w : ℝ) + r g x.site - r g y.site) / 16 ∨
      (r g y.site ≤ r g x.site ∧ gap ≤ w)) :
    price g dist bottom x + gap ≤ price g dist bottom y := by
  have gain := PhysicalPrices.passive_same (d := (dist x.site : ℝ)) (m := bottom x)
    (envelope_pair g leg.1 leg.2.1) (radii leg).2 (radii leg).1
  have paidTail : price g dist bottom x + gap ≤
      PhysicalPrices.passive (dist y.site) (r g y.site) (envelope g y.site) (bottom x) := by
    unfold price
    rw [← tight_leg metric leg]
    rcases paid with regular | ⟨fall,unit⟩
    · linarith [gain.1]
    · linarith [gain.2 fall]
  exact paidTail.trans (price_native g dist bottom band)

theorem short_price (metric : Metric (s := s) (es := es) dist) {x y : Address n} {w : ℝ≥0}
    (leg : Leg g j x w y) (bottom : Address n → ℝ) (newNative : bottom y ≤ r g y.site)
    (drop : 2*r g y.site ≤ bottom x) (gap : ℝ) (paid : gap ≤ bottom x/16) :
    price g dist bottom x + gap ≤ price g dist bottom y := by
  have gain := PhysicalPrices.passive_reset (d := (dist x.site : ℝ)) (envelope_pair g leg.1 leg.2.1)
    (radii leg).2 (radii leg).1 newNative drop
  unfold price
  rw [← tight_leg metric leg]
  linarith

theorem long_price (metric : Metric (s := s) (es := es) dist) {x y : Address n} {w : ℝ≥0}
    (leg : Leg g j x w y) (bottom : Address n → ℝ) (newNative : bottom y ≤ r g y.site)
    (long : 4 * max (r g x.site) (r g y.site) < (w : ℝ)) (gap : ℝ)
    (paid : gap ≤ max (((w : ℝ) + r g x.site + r g y.site) / 786432)
      (max (2*r g x.site/65536) (2*r g y.site/65536))) :
    price g dist bottom x + gap ≤ price g dist bottom y := by
  have xBound := le_max_left (r g x.site) (r g y.site)
  have yBound := le_max_right (r g x.site) (r g y.site)
  have old : 0 ≤ r g x.site := (radius g x.site).coe_nonneg
  have new : 0 ≤ r g y.site := (radius g y.site).coe_nonneg
  apply same_price metric leg bottom (.inr newNative) gap
  apply Or.inl
  apply paid.trans
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Numeric alternatives for the actual passive predecessor obstacle
after the selected body memory and layout have been installed. -/
inductive GateCharge (g : HardeningPipeline.Geometry es p) (bottom : Address n → ℝ) (x y : Address n)
    (w : ℝ≥0) (gap : ℝ) : Prop
  | regular (memory : bottom y = bottom x ∨ bottom y ≤ r g y.site)
      (paid : gap ≤ 13 * ((w : ℝ) + r g x.site - r g y.site) / 16 ∨
        (r g y.site ≤ r g x.site ∧ gap ≤ w))
  | shortReset (nativeTarget : bottom y ≤ r g y.site) (drop : 2*r g y.site ≤ bottom x)
      (paid : gap ≤ bottom x/16)
  | longReset (nativeTarget : bottom y ≤ r g y.site) (long : 4 * max (r g x.site) (r g y.site) < (w : ℝ))
      (paid : gap ≤ max (((w : ℝ) + r g x.site + r g y.site) / 786432)
        (max (2*r g x.site/65536) (2*r g y.site/65536)))

/-- Convert the per-layout raw obstacle to the exact typed gate
predecessor inequality used by the native selected program. -/
theorem predecessor (C : Context g) (metric : Metric (s := s) (es := es) dist)
    (job : NativeRootForest.Job (Address n) (Address n)) {x y : Address n} {w : ℝ≥0} (leg : Leg g j x w y)
    (geometry : let loc := job.location
      loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
        (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧ ∃ bottom,
          loc.ports = NativeRoles.ports g C.placed job.id bottom ∧
          GateCharge g bottom x y w (barrier (loc.address (loc.ports.ticket x)) (loc.address (loc.ports.ticket y))))) :
    let loc := job.location
    loc.ports.ticketRoot x < loc.ports.ticketRoot y ∨
      (loc.ports.ticketRoot x = loc.ports.ticketRoot y ∧
        loc.ports.adjust x (dist x.site) + barrier (loc.address (loc.ports.ticket x))
          (loc.address (loc.ports.ticket y)) ≤ loc.ports.adjust y (dist y.site)) := by
  apply geometry.imp_right
  intro ⟨shared,bottom,ports,charge⟩
  have fromSoft : x.role ≠ .hard := by
    rcases leg.2.2.1 with h | h <;> rw [h] <;> decide
  have toSoft : y.role ≠ .hard := by
    rcases leg.2.2.2.1 with h | h | h <;> rw [h] <;> decide
  refine ⟨shared,?_⟩
  rw [actual_price C job bottom ports dist fromSoft,actual_price C job bottom ports dist toSoft]
  cases charge with
  | regular memory paid => exact same_price metric leg bottom memory _ paid
  | shortReset nativeTarget drop paid => exact short_price metric leg bottom nativeTarget drop _ paid
  | longReset nativeTarget long paid => exact long_price metric leg bottom nativeTarget long _ paid

end UndirectedSSSP.NativePassivePayments
