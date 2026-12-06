import NativeGraftNativeEntry
import NativeExteriorPrices

/-! Numerical exterior costs of the registered regular-delay profile.
A hard donor and an early callback are stationary. A late callback pays
only its own rear movement. The guarded case uses the budget of the
larger-radius endpoint and the original edge's two radius inequalities. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftExteriorFees
open scoped NNReal
open NativeRoles (Role SiteData)
open NativeGraftPassivePrices (delta epsilon)

inductive Mode where
  | hard | high | low

def Donor : Mode → Role → Prop
  | .hard,r => r=.hard
  | .high,r => r=.early ∨ r=.earlyClone
  | .low,r => r=.late ∨ r=.lateClone

def Moved : Mode → ℝ → ℝ
  | .low,a => 2*epsilon*a
  | _,_ => 0

def Z : Mode → ℝ → ℝ → ℝ → ℝ
  | .hard,d,_,_ => d
  | .high,d,a,beta => d+a-8*beta
  | .low,d,a,_ => d+a/32

def rear : Mode → ℝ → ℝ
  | .low,a => a
  | _,_ => 0

def advance : Mode → ℝ → ℝ
  | .high,beta => beta
  | _,_ => 0

theorem price (mode : Mode) (f : ℝ≥0) {u v : Role} (x y : SiteData n g) (w : ℝ≥0)
    (tail : Donor mode u) (head : v=.entry ∨ v=.hard) (outside : NativeDelays.interior x y=false) :
    (NativeDelays.row delta f u v x y w).work=
      (if f*(x.radius+y.radius)≤w then delta*(w:ℝ) else if x.radius+y.radius≤w then
        delta*((w:ℝ)-x.radius-y.radius + rear mode x.radius + advance mode x.envelope.beta)
       else delta*max (NativeDelays.highBudget x y:ℝ) (max (rear mode x.radius) 0)) := by
  rw [NativeDelays.row,ite_eq_right (by simp [outside])]
  split
  · simp [*]
  · split
    · simp only [*]
      change (delta:ℝ)*(((w:ℝ)-x.radius-y.radius)+(if NativeDelays.lateTail u then (x.radius:ℝ) else 0)+
        (if NativeDelays.front v then (y.radius:ℝ) else 0)+(if NativeDelays.earlyTail u then x.envelope.beta else 0))=_
      cases mode <;> first | obtain rfl := tail | rcases tail with rfl|rfl
      all_goals rcases head with rfl|rfl <;> simp [NativeDelays.lateTail,NativeDelays.earlyTail,NativeDelays.front,rear,advance]
    · simp only [*]
      cases mode <;> first | obtain rfl := tail | rcases tail with rfl|rfl
      all_goals rcases head with rfl|rfl <;> rfl

theorem fund (mode : Mode) (f : ℝ≥0) (large : 4≤f) {u v : Role} (x y : SiteData n g) (w : ℝ≥0)
    (tail : Donor mode u) (head : v=.entry ∨ v=.hard) (outside : NativeDelays.interior x y=false)
    (d key : ℝ) (bound : key≤Z mode d x.radius x.envelope.beta)
    (zero : mode=.hard→x.radius=0) (beta : 0≤x.envelope.beta)
    (near : (x.radius:ℝ)≤y.radius+w) (far : (y.radius:ℝ)≤x.radius+w)
    (guarded : w<x.radius+y.radius → (x.radius<y.radius ∧ 64*(x.radius:ℝ)≤y.budget) ∨
      (y.radius≤x.radius ∧ 64*(y.radius:ℝ)≤x.budget ∧ (x.budget:ℝ)≤x.envelope.beta ∧ (x.budget:ℝ)≤x.radius/1048576)) :
    key+max (NativeDelays.row delta f u v x y w).work (Moved mode x.radius)≤d+w-y.radius+(if w<x.radius+y.radius then (y.budget:ℝ)/8 else 0) := by
  rw [price mode f x y w tail head outside]
  have coefficient : (delta:ℝ)=1/786432 := by norm_num [delta]
  rw [coefficient]
  have a := x.radius.coe_nonneg
  have b := y.radius.coe_nonneg
  have wpos := w.coe_nonneg
  have budget := y.budget.coe_nonneg
  have ub : key≤d+2*(x.radius:ℝ) := by cases mode <;> simp only [Z] at bound <;> linarith
  have move : Moved mode x.radius≤2*epsilon*(x.radius:ℝ) := by cases mode <;> simp only [Moved,epsilon] <;> linarith
  split
  · rename_i big
    have total : 4*(x.radius+y.radius)≤w := (mul_le_mul_of_nonneg_right large (show 0≤x.radius+y.radius from zero_le)).trans big
    have enough : x.radius+y.radius≤w := (show x.radius+y.radius≤4*(x.radius+y.radius) by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ≥0)≤4 by norm_num) (show 0≤x.radius+y.radius from zero_le)).trans total
    rw [ite_eq_right (not_lt_of_ge enough),add_zero]
    have strongly : 4*((x.radius:ℝ)+y.radius)≤w := by exact_mod_cast total
    rw [add_max,max_le_iff]
    constructor <;> simp only [epsilon] at * <;> linarith
  · split
    · rename_i sums
      rw [ite_eq_right (not_lt_of_ge sums),add_zero]
      have sum : (x.radius:ℝ)+y.radius≤w := by exact_mod_cast sums
      cases mode with
      | hard =>
        have eq := zero rfl
        rw [eq] at *
        simp only [Z,Moved,rear,advance,NNReal.coe_zero,sub_zero,add_zero] at *
        rw [add_max,max_le_iff];constructor <;> linarith
      | high =>
        simp only [Z,Moved,rear,advance,delta] at *
        rw [add_max,max_le_iff];constructor <;> linarith
      | low =>
        simp only [Z,Moved,rear,advance,delta,epsilon] at *
        rw [add_max,max_le_iff];constructor <;> linarith
    · rename_i small
      rw [ite_eq_left (lt_of_not_ge small)]
      rcases guarded (lt_of_not_ge small) with ⟨asc,grant⟩|⟨desc,pays,bx,minor⟩
      · rw [NativeDelays.highBudget,ite_eq_left asc]
        have ext (m : Mode) : max (rear m x.radius) 0≤x.radius := by cases m <;> simp [rear,a]
        have held : max (y.budget:ℝ) (max (rear mode x.radius) 0)=y.budget :=
          max_eq_left ((ext mode).trans (by linarith))
        rw [held,add_max,max_le_iff]
        constructor <;> simp only [epsilon] at * <;> linarith
      · rw [NativeDelays.highBudget,ite_eq_right (not_lt_of_ge desc)]
        have cheap := x.budget.coe_nonneg
        cases mode with
        | hard =>
          have none := zero rfl
          rw [none,zero_add] at small
          have easy : (y.radius:ℝ)≤w := by rw [none] at far; simpa using far
          exact (small (by exact_mod_cast easy)).elim
        | high =>
          simp only [Z,Moved,rear,delta,max_self,max_eq_left cheap] at *
          rw [add_max,max_le_iff];constructor <;> linarith
        | low =>
          simp only [Z,Moved,rear,delta,epsilon,max_eq_left a] at *
          rw [max_eq_right (by linarith : (x.budget:ℝ)≤x.radius),add_max,max_le_iff]
          constructor <;> linarith

end UndirectedSSSP.NativeGraftExteriorFees
