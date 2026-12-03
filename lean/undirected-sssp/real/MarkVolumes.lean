import MarkArms
import MarkOctaves

/-! Actual witness-prefix and dyadic charge estimates for nearest marks.
Every paid record is an incidence of the given input spanning tree. -/
namespace UndirectedSSSP.MarkVolumes
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W Route)
open UndirectedSSSP.NearGraph
open UndirectedSSSP.MarkArms (Good)
open UndirectedSSSP.NearestMarks (Walk tails)
open UndirectedSSSP.NearCalendar (K comparison)
open UndirectedSSSP.Geometry (UnitPricing)
noncomputable section

/-- A distance charge uses division only in the accounting of performed
work. The executable calendar construction does not evaluate these ratios. -/
def pricing : UnitPricing W W where
  cost := (·/·)
  one := 1
  antitone := fun w {_ _} positive order => div_le_div_of_nonneg_left (show 0 ≤ w from zero_le) (lt_of_not_ge positive) order
  monotone := fun u bound => div_le_div_of_nonneg_right bound (show 0 ≤ u from zero_le)
  dyadic := by
    intro w u pos
    have hu : u ≠ 0 := (lt_of_not_ge pos).ne'
    change w/(u+u)+w/(u+u)= w/u
    rw [←add_div]
    apply (div_eq_div_iff (add_pos (lt_of_not_ge pos) (lt_of_not_ge pos)).ne' hu).mpr
    ring
  additive := fun _ _ _ _ => add_div _ _ _
  zeroMass := fun _ _ => zero_div _
  unitMass := fun _ pos => div_self (lt_of_not_ge pos).ne'

theorem octave_formula (b : W) (i : Nat) : Geometry.octave b i = b*2^i := by
  induction i with
  | zero => simp [Geometry.octave]
  | succ i ih => simp only [Geometry.octave,Geometry.double,ih,pow_succ]; ring

private theorem spacing (base : W) {i : Nat} (is : List Nat) (asc : (i::is).Pairwise (·<·)) :
    Geometry.DoublesAbove (Geometry.octave base i) (is.map (Geometry.octave base)) := by
  induction is generalizing i with
  | nil => trivial
  | cons j rest ih => exact ⟨Geometry.same_table_doubles _ ((List.pairwise_cons.mp asc).1 _ List.mem_cons_self),ih (List.pairwise_cons.mp asc).2⟩

/-- For a fixed original directed edge, arbitrary distinct active octaves
of a single comparison component charge at most four. Missing octaves and
arbitrary positive origins are allowed. -/
theorem single_edge (origin w : W) (positive : 0<origin) (indices : List Nat)
    (ordered : indices.Pairwise (·<·)) (active : ∀ i ∈ indices, w ≤ 2*(origin*2^i)) :
    (indices.map (fun i => w/(origin*2^i))).sum ≤ 4 := by
  have tot : ∀ xs : List W, Geometry.total xs = xs.sum := by
    intro xs; induction xs with | nil => rfl | cons a xs ih => simp [Geometry.total,ih]
  cases indices with
  | nil => simp
  | cons i is =>
    have pos : 0<Geometry.octave origin i := by rw [octave_formula]; positivity
    have bd : w ≤ Geometry.multiple (Geometry.octave origin i) 2 := by
      simpa [Geometry.multiple,octave_formula,two_mul] using active i List.mem_cons_self
    have h := Geometry.calendar_edge_charge pricing w (Geometry.octave origin i) _ 2 bd
      (not_le_of_gt pos) (spacing origin is ordered)
    have four : (1:W)+1+(1+1)=4 := by norm_num
    simpa [tot,pricing,Geometry.double,Geometry.multiple,octave_formula,List.map_map,Function.comp_def,four] using h

/-- An explicit directed input-tree incidence, with the actual price retained. -/
structure Leg (g : MarkTree.Tree W) where
  u : V g
  w : W
  v : V g

def cost {g : MarkTree.Tree W} (legs : List (Leg g)) := (legs.map Leg.w).sum

inductive Script (g : MarkTree.Tree W) : V g → V g → List (Leg g) → Prop
  | nil (x) : Script g x x []
  | cons {x y z w rest} : treeEdge g x w y → w ≤ level g x → level g y ≤ level g x →
      Script g y z rest → Script g x z (⟨x,w,y⟩::rest)

private theorem materialize {g : MarkTree.Tree W} {x q : V g} (p : Walk (Good g) x q) :
    ∃ legs, Script g x q legs ∧ legs.map Leg.u = tails p := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons x y q edge p ih =>
    obtain ⟨w,he,price,drops⟩ := edge
    obtain ⟨legs,s,eq⟩ := ih
    exact ⟨_,.cons he price drops s,by simp [tails,eq]⟩

private theorem reprices {g : MarkTree.Tree W} {x q : V g} {legs : List (Leg g)} (p : Script g x q legs) :
    Route (treeEdge g) x q legs.length (cost legs) ∧ cost legs ≤ legs.length*level g x := by
  induction p with
  | nil => exact ⟨.nil _,by simp [cost]⟩
  | @cons x y z w rest edge pays drops _ ih =>
    have bound := add_le_add pays (ih.2.trans (mul_le_mul_of_nonneg_left drops (show 0 ≤ (rest.length:W) from zero_le)))
    exact ⟨.cons edge ih.1,by simpa [cost,Nat.cast_add,add_mul,add_comm] using bound⟩

private theorem has_price {g : MarkTree.Tree W} {x q : V g} {legs : List (Leg g)}
    (p : Script g x q legs) (r : Leg g) (mem : r ∈ legs) : treeEdge g r.u r.w r.v := by
  induction p with
  | nil => cases mem
  | cons edge _ _ _ ih => exact (List.mem_cons.mp mem).elim (fun same => same ▸ edge) ih

/-- The prefix includes the first factor-8k drop, if present. Its head
may be outside the comparison component, but its tail is still inside. -/
def charged {g : MarkTree.Tree W} (k : Nat) : List (Leg g) → List (Leg g)
  | [] => []
  | e::es => if K k*level g e.v < level g e.u then [e] else e :: charged k es

theorem charged_sublist {g : MarkTree.Tree W} (k : Nat) (legs : List (Leg g)) : List.Sublist (charged k legs) legs := by
  induction legs with
  | nil => rfl
  | cons e es ih =>
    simp only [charged]
    split
    · exact List.Sublist.cons₂ _ (List.nil_sublist _)
    · exact ih.cons₂ _

private theorem remains {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es) {k : Nat} (pk : 0<k)
    {x q : V g} {legs : List (Leg g)} (p : Script g x q legs) :
    ∀ e ∈ charged k legs, comparison es k e.u = comparison es k x ∧
      e.w ≤ level g e.u ∧ level g e.u ≤ level g x := by
  induction p with
  | nil => simp [charged]
  | @cons x y z w rs edge pays drops _ ih =>
    intro e mem
    by_cases large : K k*level g y < level g x
    · simp [charged,large] at mem; subst e; exact ⟨rfl,pays,le_rfl⟩
    · rcases (List.mem_cons.mp (by simpa [charged,large] using mem)) with rfl | later
      · exact ⟨rfl,pays,le_rfl⟩
      · have b1 : (1:W) ≤ K k := one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast pk)
        have ratio := drops.trans (show level g x ≤ K k*level g x by simpa only [one_mul] using mul_le_mul_of_nonneg_right b1 (show 0 ≤ (level g x) from zero_le))
        have same := NearCalendar.comparison_join (mst.included edge) ⟨le_of_not_gt large,ratio⟩
        exact ⟨(ih e later).1.trans same.symm,(ih e later).2.1,(ih e later).2.2.trans drops⟩

private theorem omitted {g : MarkTree.Tree W} {k : Nat} {x q : V g} {legs : List (Leg g)}
    (p : Script g x q legs) (size : legs.length ≤ k) {h : W} (low : level g x ≤ 2*h) :
    cost legs ≤ cost (charged k legs)+h/4 := by
  induction p with
  | nil => simp [charged,cost]
  | @cons x y z w rest edge pays drops sub ih =>
    have cap : rest.length ≤ k := by simp only [List.length_cons] at size; omega
    by_cases large : K k*level g y < level g x
    · have priced := (reprices sub).2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap : (rest.length:W)≤k) zero_le)
      have upper : (k:W)*level g y ≤ h/4 := by
        have hl : (level g x:ℝ) ≤ 2*(h:ℝ) := by exact_mod_cast low
        change (((8:W)*(k:W)*level g y:W):ℝ)<(level g x:ℝ) at large
        have gap : 8*(k:ℝ)*(level g y:ℝ) < (level g x:ℝ) := by simpa using large
        change (((k:W)*level g y:W):ℝ) ≤ ((h/4:W):ℝ)
        simp only [NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_div,NNReal.coe_ofNat]
        linarith only [gap,hl]
      simpa [cost,charged,large] using add_le_add_left (priced.trans upper) w
    · simpa [cost, charged, large, add_assoc] using ih cap (drops.trans low)

/-- Every actual positive calendar vertex has a chargeable, simple list of
original edges lying in its own comparison component. Its additive U is
covered up to a single quarter-spacing. -/
theorem prefix_for_vertex {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hm : ∃ q : Site g, mark q) {k : Nat} (pk : 0<k) (small : NearestMarks.BranchesSmall g k)
    (x : V g) (h : W) (within : level g x ≤ 2*h) :
    ∃ paidRows : List (Leg g), (paidRows.map Leg.u).Nodup ∧ upper g x ≤ cost paidRows+h/4 ∧
      ∀ e ∈ paidRows, treeEdge g e.u e.w e.v ∧ comparison es k e.u = comparison es k x ∧
        e.w ≤ level g e.u ∧ level g e.u ≤ 2*h := by
  obtain ⟨q,mq,p,simple,avoid⟩ := MarkArms.simple_arm hm x
  obtain ⟨legs,script,tailsEq⟩ := materialize p
  have cap : legs.length ≤ k := by simpa [Walk.length,←tailsEq] using MarkArms.arm_hops small p simple avoid
  have allSimple : (legs.map Leg.u).Nodup := by
    rw [tailsEq]
    exact (List.nodup_append.mp ((NearestMarks.tails_support p) ▸ simple)).1
  have uc : upper g x ≤ cost legs := by
    have p' := (reprices script).1.lift (number g).symm (fun e => e)
    obtain ⟨_,U,_,hU,_,_,_,_,least⟩ := TreeUpper.attained_pair ((number g).symm x) hm
    simpa [upper,hU] using (least _ mq).trans (TreeUpper.distance_lower p')
  refine ⟨charged k legs,((charged_sublist k legs).map _).nodup allSimple,uc.trans (omitted script cap within),?_⟩
  intro e mem
  have keep := remains mst pk script e mem
  exact ⟨has_price script e ((charged_sublist k legs).subset mem),keep.1,keep.2.1,keep.2.2.trans within⟩

end
end UndirectedSSSP.MarkVolumes
