import NativeInnerScaleOwners
import NativeGraftNormalizedSource

/-! An independent ratio bound for any genuine calibrated atom subtree.
A strict change of its numerical unit at least halves the old unit.
The potential 2M/p pays for reopening such a subtree; after cancellation
only the physical edge of the present fork remains. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedDyadicMass
open NativeMergeHierarchy (Tree Link)
open NativeGraftPositiveScale (Input Edge view)
open NativeScaleRoots (Header Level)
open NativeScaleClocks (clocks)
open NativePreplacementClocks (weight)
variable {n : Nat} {I : Type*}
local notation "CT" => Tree n (Edge n) ℝ

def Step (p : Option ℝ) (u : ℝ) := ∀v,p=some v→u=v ∨ u+u≤v

def Spaced : Option ℝ→Tree n I ℝ→Prop
  | _,.leaf _ => True
  | p,.join l e r => Step p e.height ∧ Spaced (some e.height) l ∧ Spaced (some e.height) r

theorem safe (C : Nat) (p : Option Header) (t : Tree n I Level) (law : NativeScaleMass.Safe C p t) :
    Spaced (p.map (fun h=>h.tape.unit)) (clocks t) := by
  induction t generalizing p with
  | leaf => trivial
  | join l e r il ir =>
    obtain ⟨_,_,_,spacing,_,left,right⟩ := law
    refine ⟨?_,il (some e.height.now) left,ir (some e.height.now) right⟩
    intro v present
    obtain ⟨a,atA,rfl⟩ := Option.map_eq_some_iff.mp present
    exact (spacing a atA).spacing

theorem reset (t : Tree n I ℝ) (p : Option ℝ) (law : Spaced p t) : Spaced none t := by
  cases t with
  | leaf => trivial
  | join l e r => exact ⟨fun _ h=>by contradiction,law.2⟩

theorem slice {t u : Input n} {T U : CT} (kept : NativeInnerScaleOwners.Slice t T u U)
    (p : Option ℝ) (law : Spaced p T) : Spaced none U := by
  induction kept generalizing p with
  | here => exact reset _ _ law
  | left s ih => exact ih _ law.2.1
  | right s ih => exact ih _ law.2.2

def bill : Input n→CT→Option ℝ→ℝ
  | .join l e r,.join L h R,p =>
    (if p=some h.height then 0 else weight (.join l e r)/h.height)+
      bill l L (some h.height)+bill r R (some h.height)
  | _,_,_ => 0

def potential : Option ℝ→ℝ→ℝ
  | none,_ => 0
  | some p,m => 2*m/p

private theorem step (u M : ℝ) (p : Option ℝ) (up : 0<u) (mass : 0≤M) (ok : Step p u) :
    (if p=some u then 0 else M/u)+potential p M≤2*M/u := by
  cases p with
  | none =>
    have g := div_nonneg mass up.le
    simp only [reduceCtorEq,ite_false,potential,add_zero,mul_div_assoc]
    linarith
  | some v =>
    rcases ok v rfl with rfl|gap
    · simp [potential]
    · have vp : 0<v := by linarith
      have ne : v≠u := by intro eq; subst v; linarith
      have bounded : 2*M/v≤M/u := (div_le_div_iff₀ vp up).mpr (by
        nlinarith only [mul_nonneg mass (sub_nonneg.mpr gap)])
      simp only [Option.some.injEq,ite_eq_right ne,potential,mul_div_assoc] at *
      linarith

private theorem mass_pos (t : Input n) : 0≤weight t :=
  List.sum_nonneg fun x hx=>by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx; exact e.id.coe_nonneg

private theorem fork (l r : Input n) (e : Edge n) :
    weight (.join l e r)=(e.id:ℝ)+weight l+weight r := by
  simp only [weight,Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append,add_assoc]

theorem measured (K : ℝ) (kp : 0≤K) (t : Input n) (real : t.Ordered)
    (bounded : ∀e∈t.links,(e.id:ℝ)≤K*e.height) (clock : CT)
    (rel : NativeScaleDivergence.Aligned (view t) clock) (p : Option ℝ) (space : Spaced p clock) :
    bill t clock p+potential p (weight t)≤4*K*(t.links.length:ℝ) := by
  induction t generalizing clock p with
  | leaf x =>
    cases rel
    cases p <;> simp [bill,potential,weight,Tree.links]
  | join l e r il ir =>
    by_cases open_ : 0<e.height
    · rw [view,dite_eq_left open_] at rel
      cases rel with
      | @join _ _ L R raw unit low high left right =>
        have hp : 0<unit := by change e.height<2*unit at high; linarith
        have lc := il real.1 (fun z h=>bounded z (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
          L left (some unit) space.2.1
        have rc := ir real.2.1 (fun z h=>bounded z (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
          R right (some unit) space.2.2
        have buy := step unit (weight (.join l e r)) p hp (mass_pos _) space.1
        have own := bounded e List.mem_cons_self
        have price : 2*(e.id:ℝ)/unit≤4*K := (div_le_iff₀ hp).mpr (by
          change e.height<2*unit at high
          nlinarith only [own,mul_nonneg kp (sub_nonneg.mpr high.le)])
        change (if p=some unit then 0 else weight (.join l e r)/unit)+
          bill l L (some unit)+bill r R (some unit)+potential p (weight (.join l e r))≤_
        rw [show (Tree.join l e r).links.length=1+l.links.length+r.links.length by simp [Tree.links] <;> omega]
        simp only [fork] at buy ⊢
        simp only [potential,mul_add,add_div,Nat.cast_add,Nat.cast_one,mul_one] at lc rc buy ⊢
        linarith only [lc,rc,buy,price]
    · have free : ∀z∈(Tree.join l e r).links,z.height≤0→(z.id:ℝ)=0 := by
        intro z held zero
        exact le_antisymm ((bounded z held).trans (mul_nonpos_of_nonneg_of_nonpos kp zero)) z.id.coe_nonneg
      have empty := NativePreplacementClocks.mass_bound _ real free
      rw [view,dite_eq_right open_] at rel empty
      cases rel
      have noMass : weight (.join l e r)=0 := le_antisymm (by simpa [NativeScaleRoots.physicalMass,Tree.links] using empty) (mass_pos _)
      rw [noMass]
      cases p <;> simp [bill,potential] <;> positivity

theorem root (K : ℝ) (kp : 0≤K) (t : Input n) (real : t.Ordered) (priced : ∀e∈t.links,(e.id:ℝ)≤K*e.height)
    (clock : CT) (aligned : NativeScaleDivergence.Aligned (view t) clock) (space : Spaced none clock) :
    bill t clock none≤4*K*(t.links.length:ℝ) := by
  simpa only [potential,add_zero] using measured K kp t real priced clock aligned none space

end UndirectedSSSP.NativeAssignedDyadicMass
