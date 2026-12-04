import NativeGraftExteriorActiveFee
import NativeExteriorBudgetPositive

/-! Opening an active soft head instead of its paired native receipt
costs at most one head-radius term in the registered working fee and one
actual head movement. The passive payment slack covers both terms and
the requested native J, E, or H phase. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftExteriorDirectOrder
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRoles (Role SiteData)
open NativeGraftExteriorFees (Mode Donor Moved)
open NativeGraftPassivePrices (delta epsilon)

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "data" => (T).get
local notation "E" => HardeningPipeline.edges q.numerical

open NativeGraftExteriorActiveFee (entry work)

theorem first (mode : Mode) (op : NativeRoles.Operation E) (from_ : Donor mode op.tail.role)
    (j : Fin (G).bodyCount) (owned : (G).owner.get op.head.site=some j)
    (apart : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (d key : ℝ) (bound : NativeGraftExteriorGrants.Allowed q mode op d key)
    (hard : mode=.hard→(data op.tail.site).hard=true) :
    key+max (NativeDelays.operation delta (P).guard T op).work (max (Moved mode (data op.tail.site).radius)
      (2*epsilon*((data op.head.site).radius:ℝ)))<d+((E).get op.id).weight := by
  let x := data op.tail.site
  let y := data op.head.site
  let w := ((E).get op.id).weight
  let m := Moved mode x.radius
  let early := (NativeDelays.operation delta (P).guard T (entry op)).work
  let raw := (NativeDelays.operation delta (P).guard T op).work
  have money := NativeGraftExteriorGrants.covers q mode (entry op) from_ (.inl rfl) apart d key bound hard
  change key+max early m≤d+w-y.radius+(if w<x.radius+y.radius then (y.budget:ℝ)/8 else 0) at money
  have bump : raw≤early+delta*y.radius := work (P).guard op.tail.role op.head.role x y w
  have grant : (y.budget:ℝ)≤y.envelope.a.eval := by
    have eq : (y.budget:ℝ)=NativeBaseEntryFunding.grant q P op.head.site := by dsimp [y];rw [NativeRoles.table_read]
    exact eq.le.trans (NativeBaseEntryFunding.envelope q op.head.site j owned)
  have radial : (y.radius:ℝ)=NativeBodyMemory.radius G op.head.site := by dsimp [y];rw [NativeRoles.table_read];rfl
  have pos : 0<(y.radius:ℝ) := radial.symm ▸ NativeMemoryRegistration.soft q P op.head.site j owned
  have caps := NativeBaseHigh.paper_caps q op.head.site j owned
  have beta := (show 0≤y.envelope.beta from NativeDelays.cached_beta_nonneg G _)
  have ap : y.envelope.a.eval≤y.envelope.beta := caps.passive
  have bp : y.envelope.beta≤2*(y.radius:ℝ)/1048576 := caps.beta
  have bz : y.envelope.b.eval≤16*(y.radius:ℝ)/1048576 := caps.active
  have money' : key+max early m≤d+w-y.radius+(y.budget:ℝ)/8 := by split at money <;> linarith [y.budget.coe_nonneg]
  have basePos : 0≤m := by cases mode <;> simp [m,Moved,epsilon,x.radius.coe_nonneg]
  have whole : key+max raw (max m (2*epsilon*(y.radius:ℝ)))≤d+w-y.radius+(y.budget:ℝ)/8+2*epsilon*y.radius := by
    have coef : (delta:ℝ)=1/786432 := by norm_num [delta]
    rw [coef] at bump
    rw [add_max,add_max,max_le_iff,max_le_iff]
    have e := (add_le_add_right (le_max_left early m) key).trans money'
    have a := (add_le_add_right (le_max_right early m) key).trans money'
    unfold epsilon
    exact ⟨by linarith,by linarith,by linarith⟩
  apply whole.trans_lt
  unfold epsilon;linarith only [grant,ap,bp,pos]

theorem rear (mode : Mode) (op : NativeRoles.Operation E) (from_ : Donor mode op.tail.role) (head : op.head.role=.late)
    (j : Fin (G).bodyCount) (owned : (G).owner.get op.head.site=some j) (distinct : op.tail.site≠op.head.site)
    (apart : NativeBodyMemory.sameBody (G).owner.get op.tail.site op.head.site=false)
    (d key : ℝ) (bound : NativeGraftExteriorGrants.Allowed q mode op d key)
    (hard : mode=.hard→(data op.tail.site).hard=true) :
    key+max (NativeDelays.operation delta (P).guard T op).work (Moved mode (data op.tail.site).radius)<
      d+((E).get op.id).weight-(data op.head.site).radius+16*(data op.head.site).envelope.beta := by
  let x := data op.tail.site
  let y := data op.head.site
  let w := ((E).get op.id).weight
  have money := NativeGraftExteriorGrants.covers q mode (entry op) from_ (.inl rfl) apart d key bound hard
  change key+max (NativeDelays.row delta (P).guard op.tail.role .entry x y w).work (Moved mode x.radius)≤
    d+w-y.radius+(if w<x.radius+y.radius then (y.budget:ℝ)/8 else 0) at money
  have equal : (NativeDelays.row delta (P).guard op.tail.role .late x y w).work=(NativeDelays.row delta (P).guard op.tail.role .entry x y w).work := by
    unfold NativeDelays.row
    repeat' split <;> rfl
  have grant : (y.budget:ℝ)≤y.envelope.beta := by
    have eq : (y.budget:ℝ)=NativeBaseEntryFunding.grant q P op.head.site := by dsimp [y];rw [NativeRoles.table_read]
    exact eq.le.trans ((NativeBaseEntryFunding.envelope q op.head.site j owned).trans (NativeBaseHigh.paper_caps q op.head.site j owned).passive)
  have pos : 0<y.envelope.beta := NativeExteriorBudgetPositive.beta q op distinct _ j owned
  change key+max (NativeDelays.row delta (P).guard op.tail.role op.head.role x y w).work (Moved mode x.radius)<_
  rw [head,equal]
  apply money.trans_lt
  change d+w-y.radius+(if w<x.radius+y.radius then (y.budget:ℝ)/8 else 0)<d+w-y.radius+16*y.envelope.beta
  split <;> linarith only [grant,pos]

end UndirectedSSSP.NativeGraftExteriorDirectOrder
