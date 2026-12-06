import NativeBranchCalendarGeometry

/-! Linear undirected component passes on the original fine bare row
ordinals. Comparison edges are selected by the actual intersecting
price windows, after four doublings per vertex. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchComponents
open scoped NNReal
open LocalArms (Uses)
open Bottleneck (Path)
open NativeBareComponents (partition block connected)
variable {nv ne branchBound : Nat} (G : NativeBranchCalendarGeometry.Geometry nv ne branchBound)
set_option quotPrecheck false
local notation "Q" => nv
local notation "src" => G.source
local notation "bare" => G.edges
local notation "rad" => NativeBranchCalendarGeometry.radius G
local notation "len" => NativeBranchCalendarGeometry.length G
local notation "row" => G.data

theorem span (x : Fin Q) : rad x≤len x ∧ len x≤(branchBound : ℝ≥0)*rad x := G.span x

def Comparison (x y : Fin Q) : Prop := rad x≤16*len y ∧ rad y≤16*len x
local notation "near" => Comparison G

def flags :=
  let E := G.edges
  let scale := (row).map (fun r => NativeNearComponents.twice 4 r.length)
  E.map (fun e => decide (((row).get e.left).radius≤scale.get e.right ∧ ((row).get e.right).radius≤scale.get e.left))
local notation "compareRows" => flags G

theorem flag_at {i} {x y : Fin Q} (e : Uses bare x i y) : (compareRows).get i=true ↔ near x y := by
  obtain ⟨r,read,_,ways⟩ := e
  obtain rfl := Option.some.inj read
  rw [flags,show ((_ : Vector _ _).map _).get i=_ from Vector.getElem_map _ i.isLt]
  have scaled (x : Fin Q) : ((row).map (fun r => NativeNearComponents.twice 4 r.length)).get x=16*len x := by
    rw [show ((_ : Vector _ _).map _).get x=_ from Vector.getElem_map _ x.isLt,NativeNearComponents.twice_eq]
    norm_num [NativeBranchCalendarGeometry.length]
    rfl
  simp only [decide_eq_true_eq,scaled,Comparison,NativeBranchCalendarGeometry.radius]
  change (rad ((bare).get i).left≤16*len ((bare).get i).right ∧ rad ((bare).get i).right≤16*len ((bare).get i).left) ↔ _
  rcases ways with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> first | exact Iff.rfl | exact and_comm

def comparison := partition (G.edges) compareRows

def comparisonAt (x : Fin Q) := (comparison G).2.owner.get x

theorem comparison_exact (x y : Fin Q) : comparisonAt G x=comparisonAt G y ↔
    Path (fun u v => ∃i,Uses bare u i v ∧ near u v) x y := by
  change block _ _ x=block _ _ y ↔ _
  rw [connected]
  exact ⟨fun p => p.mono (fun ⟨i,e,h⟩ => ⟨i,e,(flag_at G e).mp h⟩),
    fun p => p.mono (fun ⟨i,e,h⟩ => ⟨i,e,(flag_at G e).mpr h⟩)⟩

theorem disjoint {x y : Fin Q} {i} (e : Uses bare x i y)
    (different : comparisonAt G x≠comparisonAt G y) :
    (16*len x<rad y ∧ rad y≤((bare).get i).weight) ∨ (16*len y<rad x ∧ rad x≤((bare).get i).weight) := by
  have gap : ¬near x y := fun h => different ((comparison_exact G x y).mpr (.cons ⟨i,e,h⟩ (.nil _)))
  have dom (x : Fin Q) : rad x≤16*len x := (NativeBranchComponents.span G x).1.trans
    (le_mul_of_one_le_left' (by norm_num))
  by_cases left : rad x≤16*len y
  · have high := lt_of_not_ge (fun right => gap ⟨left,right⟩)
    have rise := (dom x).trans_lt high
    exact .inl ⟨high,(le_max_right _ _).trans (G.change e rise.ne)⟩
  · have high := lt_of_not_ge left
    have fall := (dom y).trans_lt high
    exact .inr ⟨high,(le_max_left _ _).trans (G.change e fall.ne')⟩


theorem localize (x : Fin Q) (b : ℝ≥0) (pos : 0<b) (floor : rad x≤16*b) (ceil : b≤len x) :
    ∃y : Fin Q,comparisonAt G y=comparisonAt G x ∧ b≤len y ∧ len y<17*b := by
  generalize eqDepth : ((G.data).get x).item.record.depth = fuel
  induction fuel using Nat.strong_induction_on generalizing x with
  | ind fuel ih =>
    obtain ⟨u,i,_,edge,dep,total,scale⟩ := G.parent x (ne_of_gt (pos.trans_le ceil))
    change len x=len u+_ at total
    change rad x=max (rad u) _ at scale
    by_cases previous : b≤len u
    · have floorU : rad u≤16*b := (le_max_left _ _).trans (scale ▸ floor)
      obtain ⟨y,cc,lo,hi⟩ := ih ((G.data).get u).item.record.depth (by omega) u floorU previous rfl
      have nearby : NativeBranchComponents.Comparison G u x := by
        have monotone : rad u≤len u := (NativeBranchComponents.span G u).1
        have left : len u≤len x := total ▸ le_add_of_nonneg_right zero_le
        exact ⟨(monotone.trans left).trans (le_mul_of_one_le_left' (by norm_num)),floor.trans (mul_le_mul_of_nonneg_left previous (by norm_num))⟩
      exact ⟨y,cc.trans ((NativeBranchComponents.comparison_exact G _ _).mpr (.cons ⟨i,edge,nearby⟩ (.nil _))),lo,hi⟩
    · refine ⟨x,rfl,ceil,?_⟩
      have w : ((bare).get i).weight≤16*b := (le_max_right _ _).trans (scale ▸ floor)
      rw [total]
      calc _ < b+16*b := add_lt_add_of_lt_of_le (lt_of_not_ge previous) w
           _ = _ := by ring


end UndirectedSSSP.NativeBranchComponents
