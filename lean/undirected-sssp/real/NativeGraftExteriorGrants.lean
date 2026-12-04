import NativeGraftExteriorFees

/-! Every genuine exterior short row uses the guarded crossing grant
certified by the original grouping. Its direction agrees with the larger
of the two actual radii used by the executable working-delay table. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftExteriorGrants
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRoles (Address)
open NativeGraftExteriorFees (Mode Donor Moved Z)
open NativeGraftPassivePrices (delta epsilon)
open OriginalOutput (Incident)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "data" => (T).get

theorem owned (v : Fin N) (soft : (data v).hard=false) : ∃ j,(G).owner.get v=some j := by
  cases o : (G).owner.get v with
  | some j => exact ⟨j,rfl⟩
  | none =>
    have marked := (NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q P) (NativeGroupedSolve.positive q)
      (P).blockPositive (P).half (P).halfPositive (P).candidate (P).comparable (P).guard (P).envelopeDenominator (P).floor v).mp o
    rw [NativeRoles.table_read] at soft
    exact Bool.noConfusion (soft.symm.trans marked)

theorem disjoint {u v : Fin N} (outside : NativeBodyMemory.sameBody (G).owner.get u v=false)
    (j : Fin (G).bodyCount) (a : (G).owner.get u=some j) : (G).owner.get v≠some j := by
  intro b
  exact Bool.noConfusion (outside.symm.trans ((NativeBodyMemory.sameBody_eq ..).mpr ⟨j,a,b⟩))

theorem before {u v : Fin N} (different : u≠v) :
    NativeGrouping.before (G).stage.old.label u v=true ∨ NativeGrouping.before (G).stage.old.label v u=true := by
  rw [NativeGrouping.before_eq_true,NativeGrouping.before_eq_true]
  rcases lt_trichotomy ((G).stage.old.label u) ((G).stage.old.label v) with lt|eq|gt
  · exact .inl (.inl lt)
  · rcases lt_or_gt_of_ne different with lt|gt
    · exact .inl (.inr ⟨eq,lt⟩)
    · exact .inr (.inr ⟨eq.symm,gt⟩)
  · exact .inr (.inl gt)

theorem grants (op : NativeRoles.Operation E)
    (apart : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false) :
    let a := data op.tail.site
    let b := data op.head.site
    let w := ((E).get op.id).weight
    w<a.radius+b.radius →
      (a.radius<b.radius ∧ 64*(a.radius:ℝ)≤b.budget) ∨
      (b.radius≤a.radius ∧ 64*(b.radius:ℝ)≤a.budget ∧ (a.budget:ℝ)≤a.envelope.beta ∧ (a.budget:ℝ)≤a.radius/1048576) := by
  intro a b w short
  let u := op.tail.site
  let v := op.head.site
  have sx : a.hard=false := by
    cases e : a.hard with
    | false => rfl
    | true => exact (not_lt_of_ge (NativeDelays.hard_contact G op (.inl e)) short).elim
  have sy : b.hard=false := by
    cases e : b.hard with
    | false => rfl
    | true => exact (not_lt_of_ge (NativeDelays.hard_contact G op (.inr e)) short).elim
  obtain ⟨j,hj⟩ := owned q u sx
  obtain ⟨k,hk⟩ := owned q v sy
  have ux := NativeMemoryRegistration.soft q P u j hj
  have vy := NativeMemoryRegistration.soft q P v k hk
  have ap : 0<(a.radius:ℝ) := by dsimp [a];rw [NativeRoles.table_read];exact ux
  have bp : 0<(b.radius:ℝ) := by dsimp [b];rw [NativeRoles.table_read];exact vy
  have separated : u≠v := fun same => disjoint q apart j hj (show (G).owner.get v=some j by rw [←same];exact hj)
  have cost : (w:ℝ)<(a.radius:ℝ)+b.radius := by exact_mod_cast short
  have xGrant : (a.budget:ℝ)=NativeBaseEntryFunding.grant q P u := by dsimp [a,u];rw [NativeRoles.table_read]
  have yGrant : (b.budget:ℝ)=NativeBaseEntryFunding.grant q P v := by dsimp [b,v];rw [NativeRoles.table_read]
  rcases before q separated with ascending|descending
  · have h := NativeBaseEntryFunding.native_grant q op.original
      (show (w:ℝ)<4*((a.radius:ℝ)+b.radius) by linarith) sx sy ascending (disjoint q apart)
    change 64*(a.radius:ℝ)≤NativeBaseEntryFunding.grant q P v ∧ NativeBaseEntryFunding.grant q P v≤(b.radius:ℝ)/1048576 at h
    rw [←yGrant] at h
    have strict : (a.radius:ℝ)<b.radius := by linarith [h.1,h.2]
    exact .inl ⟨by exact_mod_cast strict,h.1⟩
  · have other (j : Fin (G).bodyCount) (ha : (G).owner.get v=some j) (hb : (G).owner.get u=some j) : False :=
      disjoint q apart j hb ha
    have h := NativeBaseEntryFunding.native_grant q op.original.reverse
      (show (w:ℝ)<4*((b.radius:ℝ)+a.radius) by linarith) sy sx descending other
    change 64*(b.radius:ℝ)≤NativeBaseEntryFunding.grant q P u ∧ NativeBaseEntryFunding.grant q P u≤(a.radius:ℝ)/1048576 at h
    rw [←xGrant] at h
    have le : (b.radius:ℝ)≤a.radius := by linarith [h.1,h.2]
    exact .inr ⟨by exact_mod_cast le,h.1,xGrant.le.trans ((NativeBaseEntryFunding.envelope q u j hj).trans (NativeBaseHigh.paper_caps q u j hj).passive),h.2⟩

theorem outside {u v : Fin N} (apart : NativeBodyMemory.sameBody (G).owner.get u v=false) :
    NativeDelays.interior (data u) (data v)=false := by
  have separated : NativeDelays.sameBody (data u) (data v)=false := by
    cases x : (G).owner.get u <;> cases y : (G).owner.get v <;>
      simpa [NativeDelays.sameBody,NativeBodyMemory.sameBody,NativeRoles.table_read,x,y] using apart
  simp [NativeDelays.interior,separated]

theorem actual (mode : Mode) (op : NativeRoles.Operation E) (fromMode : Donor mode op.tail.role)
    (head : op.head.role=.entry ∨ op.head.role=.hard)
    (apart : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (d key : ℝ) (bound : key≤Z mode d (data op.tail.site).radius (data op.tail.site).envelope.beta)
    (hard : mode=.hard→(data op.tail.site).hard=true) :
    key+max (NativeDelays.operation delta (P).guard T op).work (Moved mode (data op.tail.site).radius)≤
      d+((E).get op.id).weight-(data op.head.site).radius+
        (if ((E).get op.id).weight<(data op.tail.site).radius+(data op.head.site).radius then ((data op.head.site).budget:ℝ)/8 else 0) := by
  have outside := outside q apart
  apply NativeGraftExteriorFees.fund mode (P).guard (by norm_num [NativeRadialCompiler.parameters]) _ _ _ fromMode head outside d key bound
    (fun eq => NativeDelays.hard_radius_zero G op.tail.site (hard eq)) (NativeDelays.cached_beta_nonneg G _)
  · rw [NativeRoles.table_read,NativeRoles.table_read]
    exact_mod_cast NativeShortestDependencies.radius_le_of_edge G op.original
  · rw [NativeRoles.table_read,NativeRoles.table_read]
    exact_mod_cast NativeShortestDependencies.radius_le_of_edge G op.original.reverse
  · exact grants q op apart

/-- A high site uses its H copy precisely when its E source was omitted
from the compiled exterior row list. These are strong edges and guarded
ascents, for which the coarser H deadline suffices. -/
def Allowed (mode : Mode) (op : NativeRoles.Operation E) (d key : ℝ) :=
  key≤Z mode d (data op.tail.site).radius (data op.tail.site).envelope.beta ∨
    mode=.low ∧ NativeRoles.earlyEligible T (P).guard op.tail.site op.head.site ((E).get op.id).weight=false ∧
    key≤d+2*((data op.tail.site).radius:ℝ)

theorem late (op : NativeRoles.Operation E) (tail : Donor .low op.tail.role) (head : op.head.role=.entry ∨ op.head.role=.hard)
    (apart : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (disabled : NativeRoles.earlyEligible T (P).guard op.tail.site op.head.site ((E).get op.id).weight=false)
    {d key : ℝ} (bound : key≤d+2*((data op.tail.site).radius:ℝ)) :
    let a := data op.tail.site
    let b := data op.head.site
    let w := ((E).get op.id).weight
    key+max (NativeDelays.operation delta (P).guard T op).work (Moved .low a.radius)≤d+w-b.radius+
      (if w<a.radius+b.radius then (b.budget:ℝ)/8 else 0) := by
  intro a b w
  have outside := outside q apart
  change key+max (NativeDelays.row delta (P).guard op.tail.role op.head.role a b w).work (Moved .low a.radius)≤_
  rw [NativeGraftExteriorFees.price .low (P).guard a b w tail head outside]
  have coefficient : (delta:ℝ)=1/786432 := by norm_num [delta]
  rw [coefficient]
  have x := a.radius.coe_nonneg
  have y := b.radius.coe_nonneg
  have z := w.coe_nonneg
  have budget := b.budget.coe_nonneg
  change key≤d+2*(a.radius:ℝ) at bound
  change (!(decide ((P).guard*(a.radius+b.radius)≤w)) && (decide (a.radius+b.radius≤w) || decide (b.radius<a.radius)))=false at disabled
  split
  · rename_i big
    have enough : 4*(a.radius+b.radius)≤w := (mul_le_mul_of_nonneg_right (by norm_num [NativeRadialCompiler.parameters] : (4:ℝ≥0)≤(P).guard) zero_le).trans big
    have real_ : 4*((a.radius:ℝ)+b.radius)≤w := by exact_mod_cast enough
    have bnd : a.radius+b.radius≤w := by exact_mod_cast (show (a.radius:ℝ)+b.radius≤w by linarith)
    rw [ite_eq_right (not_lt_of_ge bnd),add_zero,add_max,max_le_iff]
    simp only [Moved,epsilon]
    constructor <;> linarith
  · rename_i small
    have info : w<a.radius+b.radius ∧ a.radius≤b.radius := by simpa [small,not_le,not_lt] using disabled
    rw [ite_eq_right (not_le_of_gt info.1),ite_eq_left info.1]
    rcases grants q op apart info.1 with ⟨order,grant⟩|⟨reverse,paid,_,tiny⟩
    · change a.radius<b.radius at order;change 64*(a.radius:ℝ)≤b.budget at grant
      rw [NativeDelays.highBudget,ite_eq_left order]
      have far : (b.radius:ℝ)≤a.radius+w := by
        dsimp [a,b,w];rw [NativeRoles.table_read,NativeRoles.table_read]
        exact_mod_cast NativeShortestDependencies.radius_le_of_edge G op.original.reverse
      simp only [NativeGraftExteriorFees.rear,max_eq_left x,Moved,epsilon]
      rw [max_eq_left (by linarith : (a.radius:ℝ)≤b.budget),add_max,max_le_iff]
      constructor <;> linarith
    · change b.radius≤a.radius at reverse
      change 64*(b.radius:ℝ)≤a.budget at paid
      change (a.budget:ℝ)≤a.radius/1048576 at tiny
      have equal := le_antisymm info.2 reverse
      have realEq : (a.radius:ℝ)=b.radius := by exact_mod_cast equal
      have impossible : (w:ℝ)<(a.radius:ℝ)+b.radius := by exact_mod_cast info.1
      exfalso;linarith

theorem covers (mode : Mode) (op : NativeRoles.Operation E) (tail : Donor mode op.tail.role)
    (head : op.head.role=.entry ∨ op.head.role=.hard) (apart : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (d key : ℝ) (limit : Allowed q mode op d key) (hard : mode=.hard→(data op.tail.site).hard=true) :
    key+max (NativeDelays.operation delta (P).guard T op).work (Moved mode (data op.tail.site).radius)≤
      d+((E).get op.id).weight-(data op.head.site).radius+
        (if ((E).get op.id).weight<(data op.tail.site).radius+(data op.head.site).radius then ((data op.head.site).budget:ℝ)/8 else 0) := by
  rcases limit with price|⟨rfl,ignored,price⟩
  · exact actual q mode op tail head apart d key price hard
  · exact late q op tail head apart ignored price

end UndirectedSSSP.NativeGraftExteriorGrants
