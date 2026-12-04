import NativeCertificateTrace

/-! Keep physical routes while changing from local center coordinates
to the actual registered hard-host coordinates. Endpoint shoulders are
charged explicitly; zero routes in a positive graph identify both the
physical site and the clock phase. -/
noncomputable section
namespace UndirectedSSSP.NativeLegCoordinates
open scoped NNReal
open NativeClockGaps (Anchors Leg Route)
open OriginalOutput (Graph OriginalWalk Incident)
variable {A B V I : Type*} {G : Graph V ℝ≥0 I} {P : Anchors A V} {Q : Anchors B V}

theorem parts {a b : A} (leg : Leg G P a b) (zero : leg.cost=0) : leg.horizontal=0 ∧ leg.vertical=0 := by
  have h := leg.horizontal.coe_nonneg
  have v := leg.vertical.coe_nonneg
  change (leg.horizontal:ℝ)+(leg.vertical:ℝ)=0 at zero
  constructor <;> apply NNReal.coe_injective <;> push_cast <;> linarith

theorem phase {a b : A} (leg : Leg G P a b) (zero : leg.cost=0) : P.offset a=P.offset b := by
  have shift := leg.shift
  rw [(parts leg zero).2,NNReal.coe_zero] at shift
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm shift (abs_nonneg _)))).symm

theorem walk_zero (positive : ∀id x w y,Incident G id x w y → 0<w)
    {a b : V} {cost : ℝ≥0} (walk : OriginalWalk G a b cost) (zero : cost=0) : a=b := by
  induction walk with
  | nil => rfl
  | @snoc x y prior w id old edge allowed ih =>
    have pos := positive id x w y edge
    exact False.elim ((ne_of_gt pos) (add_eq_zero.mp zero).2)

theorem site (positive : ∀id x w y,Incident G id x w y → 0<w)
    {a b : A} (leg : Leg G P a b) (zero : leg.cost=0) : P.site a=P.site b :=
  walk_zero positive leg.path.walk (parts leg zero).1

def pull (f : B→A) (sites : ∀b,Q.site b=P.site (f b)) (phases : ∀b,Q.offset b=P.offset (f b))
    {x y : B} (leg : Leg G P (f x) (f y)) : Leg G Q x y where
  horizontal := leg.horizontal
  path := by rw [sites x,sites y];exact leg.path
  vertical := leg.vertical
  shift := by rw [phases x,phases y];exact leg.shift

theorem pull_cost (f : B→A) (sites : ∀b,Q.site b=P.site (f b)) (phases : ∀b,Q.offset b=P.offset (f b))
    {x y : B} (leg : Leg G P (f x) (f y)) : (pull f sites phases leg).cost=leg.cost := rfl

def through {a b : A} (leg : Leg G P a b) (x y : B) {left right : ℝ≥0}
    (enter : Route G (Q.site x) (P.site a) left) (leave : Route G (P.site b) (Q.site y) right)
    (fromPhase : Q.offset x=P.offset a) (toPhase : Q.offset y=P.offset b) : Leg G Q x y where
  horizontal := left+leg.horizontal+right
  path := .join (.join enter leg.path) leave
  vertical := leg.vertical
  shift := by rw [fromPhase,toPhase];exact leg.shift

theorem through_cost {a b : A} (leg : Leg G P a b) (x y : B) {left right : ℝ≥0}
    (enter : Route G (Q.site x) (P.site a) left) (leave : Route G (P.site b) (Q.site y) right)
    (fromPhase : Q.offset x=P.offset a) (toPhase : Q.offset y=P.offset b) :
    (through leg x y enter leave fromPhase toPhase).cost=(left:ℝ)+leg.cost+(right:ℝ) := by
  simp only [through,Leg.cost,NNReal.coe_add]
  ring

end UndirectedSSSP.NativeLegCoordinates
