import NativeAssignedGraftRetired
import NativeAssignedMountedSharedScope
import NativeGraftSharedCatchup

/-! The actual observer sharing a promoted high container either has
the lifted receipt retired or can pay a scalar move to the named sentinel. -/
noncomputable section
set_option maxHeartbeats 3400000
set_option Elab.async false
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedGraftSharedCatchup
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeMemoryCopies (old bottom)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeAssignedGraftChoice (Chosen actual)
open NativeAssignedGraftEntryPayment (Received)
open NativeGraftPassivePaths (Witness)
open NativePreparedQuotedObservations (Seen)
open NativeCopiedReceipts (compiled)
open NativeCopiedBoundary (label)
open NativeRoles (Address)
open NativeOldRegistration (test base)
open NativeBodyMemory (radius)
open NativeBodyPaths (Seed Leg)
open RawRetirement (Protected)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "inside" => NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
variable (routing : NativeAssignedGraftChoice.Routing q limit)
local notation "K" => capacity q D
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "clock" => (cfg).family.clock
local notation "scope" => (cfg).family.scope

variable (compare : DecidableLE ℝ)
theorem actual {pick : Address N→Fin K} (choose : Chosen q limit pick) (start : Fin N) (root : Received q limit routing compare pick start)
    (j : Fin (G).bodyCount) (v : Fin N) (owned : (G).owner.get v=some j) (walk : Protected (Seed start) (Leg G j) ⟨v,.receipt⟩)
    (a y : Handle q D) (now : Seen q P D (cfg) routing compare a) (named : y.role=⟨v,.sentinel⟩) (slot : old y.slot=pick ⟨v,.sentinel⟩)
    (observer : (G).owner.get a.site=some j) (home : (clock a).tree=(clock y).tree) (shared : scope a=scope y) :
    let rad := radius G v
    let fee := 2*rad/65536
    ∃t : Handle q D,Witness q (.mounted limit) pick ⟨v,.receipt⟩ t ∧ t∈roster q P D ∧
      (now.record.2.bank.done t=some (label q v) ∨
        (test fee (clock a) (clock y)=true ∧ now.record.1.key+fee<(label q v:ℝ)+rad-((T).get v).envelope.b.eval)) := by
  intro rad fee
  obtain ⟨seed,entry,a0,past,write,paid⟩ := root
  obtain ⟨t,valid,chain⟩ := NativeAssignedGraftPassivePaths.lift q limit choose seed walk
  let select := NativePreparedQuotedSelection.closure q P D (cfg) (NativeAssignedGraftChoice.actual q limit pick ⟨start,.entry⟩) entry
  have path : Protected select.seed select.leg t := chain
  have listed := (NativeAssignedGraftPassivePaths.roster_iff q limit t).mpr (select.covered _ path)
  refine ⟨t,valid,listed,?_⟩
  by_cases ready : now.record.2.bank.done t=some (label q v)
  · exact .inl ready
  have phase := NativeAssignedMountedPassivePayments.completed q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon routing compare
    (by norm_num [delta]) (by norm_num [epsilon]) (by norm_num [epsilon,delta]) past _ entry write paid j (NativeScopedGraftOwner.start q j walk owned)
    now.root now.opened now.sample now.archived (by rw [now.handle];exact observer)
  have oldEq : old t.slot=old y.slot := valid.slot.trans slot.symm
  have roles : base t.role=base y.role := by rw [valid.role,named];rfl
  have roots := congrArg OrderedCuts.Location.tree (NativeAssignedMountedTerminals.old_base q P D delta 0 (inside) delta.coe_nonneg (guard) t y roles oldEq)
  have same : (clock t).tree=(clock a).tree := roots.trans home.symm
  have atV : y.site=v := congrArg Address.site named
  have priceRad : (((T).get v).radius:ℝ)=rad := by rw [NativeRoles.table_read];rfl
  have positiveRad : 0<rad := NativeMemoryRegistration.soft q P v j owned
  have tiny : NativeMemoryRegistration.micro q≤rad/1048576 := NativeMemoryUnit.soft q P v j owned
  have amount : max (NativeMemoryRegistration.micro q) (2*epsilon*radius G y.site)=fee := by
    rw [atV];change max _ (2*epsilon*rad)=2*rad/65536
    unfold epsilon;rw [max_eq_right (by linarith)];ring
  have tests := NativeAssignedMountedSharedScope.actual q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon (by norm_num [epsilon]) t a y listed roles oldEq home shared
  rw [amount] at tests
  have blocked : now.record.1.key<NativeCopiedRows.adjust T (bottom M) t (label q v)+fee := by
    apply lt_of_not_ge
    intro onTime
    have fits := NativePreparedQuotedGate.admits_at q P D (cfg) routing compare now t (label q v) fee (by dsimp [fee];linarith) same tests.1 onTime
    have atT : t.site=v := congrArg Address.site valid.role
    rw [←atT] at ready fits
    exact ready (phase.2 t path fits)
  have value : NativeCopiedRows.adjust T (bottom M) t (label q v)=PhysicalPrices.passive (label q v) rad ((T).get v).envelope.a.eval (bottom M t) := by
    unfold NativeCopiedRows.adjust;rw [valid.role];change PhysicalPrices.passive _ ((T).get v).radius _ _=_
    rw [priceRad]
  rw [value] at blocked
  have caps := NativeBaseHigh.paper_caps q v j owned
  refine .inr ⟨tests.2,PhysicalPrices.same_container (r:=rad) positiveRad caps.passive ?_ ?_ ?_ blocked⟩
  · exact priceRad ▸ caps.beta
  · exact priceRad ▸ caps.active
  · dsimp [fee];linarith

end UndirectedSSSP.NativeAssignedGraftSharedCatchup
