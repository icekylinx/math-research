import NativeAssignedQuotedConfiguration
import NativeAssignedMountedAliasMotion
import NativeAssignedMountedProxyCharge
import NativeAssignedMountedActiveShort
import NativeGraftActiveCharge

/-! Register and charge the physical family before substituting the
complete input-generated forest. This keeps the proofs uniform in the
forest and avoids repeatedly reducing its executable constructor. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedOperational
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeCopiedReadyRows (Scope proxy)
open NativeBodyMemory (radius)
open NativeMemoryCopies (old)
open NativeMemoryOperating (currentRow)
open NativeOldRegistration (base test)
open NativeGraftPassivePrices (delta epsilon)
open NativeMemoryRegistration (micro)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "N" => q.addresses.size
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "positive" => NativeMemoryRegistration.micro_positive q

section Rows
variable (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (nonneg : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "cfg" => NativeAssignedQuotedConfiguration.configuration q p D δ seed inside nonneg guard η (micro q) positive
local notation "L" => NativePreparedQuotedLayout.raw q p D (cfg)
local notation "ops" => NativeRoles.operations E T p.guard

theorem registered (r : currentRow q D) :
    r∈NativeCopiedRows.register (ops) (L).placement (L).permits ↔
      r∈NativeCopiedRows.register (ops) (NativeMemoryRegistration.raw q p D δ η seed).placement
        (NativeMemoryRegistration.raw q p D δ η seed).permits :=
  NativeAssignedMountedRows.rows q p D δ seed inside nonneg guard η r

end Rows

section Charge
variable (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (guard : 1≤p.guard)
local notation "cfg" => NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (micro q) positive
local notation "L" => NativePreparedQuotedLayout.raw q p D (cfg)
local notation "clock" => (cfg).family.clock
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T p.guard) (L).placement (L).permits

abbrev Paid (cost : ℝ→ℝ→ℝ→ℝ) (r : currentRow q D) (a : Handle q D) : Prop :=
  test (cost ((E).get r.op.id).weight (radius G r.tail.site) (radius G r.head.site)) (clock a) (clock r.head)=true

theorem working (cost : ℝ→ℝ→ℝ→ℝ)
    (formula : ∀w x y,cost w x y=max ((w+x+y)/786432) (max (2*x/65536) (2*y/65536)))
    (r : currentRow q D) (stored : r∈kept) (a : Handle q D)
    (fromReceipt : r.tail.role.role=.receipt) (slots : old r.launchSlot=old r.fromSlot)
    (launcher : proxy r∈roster q p D) (here : Scope T (L).placement a r)
    (j : Fin (G).bodyCount) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j) :
    Paid q p D seed inside guard cost r a := by
  change test (cost ((E).get r.op.id).weight (radius G r.tail.site) (radius G r.head.site)) (clock a) (clock r.head)=true
  have ep : 0≤epsilon := by norm_num [epsilon]
  have baseEq : base (proxy r).role=base r.tail.role := by
    change (⟨r.tail.site,.sentinel⟩ : NativeRoles.Address N)=⟨r.tail.site,_⟩
    rw [fromReceipt]
  let x := (radius G r.tail.site:ℝ)
  let y := (radius G r.head.site:ℝ)
  let w := (((E).get r.op.id).weight:ℝ)
  have paid := NativeAssignedMountedAliasMotion.actual q p D delta seed inside delta.coe_nonneg guard epsilon r stored (proxy r) baseEq slots _ _
    (NativeAssignedMountedMotion.amount q p D delta seed inside delta.coe_nonneg guard epsilon ep (proxy r)) (NativeAssignedMountedMotion.amount q p D delta seed inside delta.coe_nonneg guard epsilon ep r.head)
  rw [NativeMemoryShort.work q p D r delta j ox oy] at paid
  change test (max ((delta:ℝ)*(w+x+y)) (max (2*epsilon*x) (2*epsilon*y))) (clock (proxy r)) (clock r.head)=true at paid
  have amount : max ((delta:ℝ)*(w+x+y)) (max (2*epsilon*x) (2*epsilon*y))=cost w x y := by
    rw [formula]
    unfold delta epsilon
    push_cast
    ring_nf
  rw [amount] at paid
  have xpos : 0≤x := NNReal.coe_nonneg _
  have cover : 2*x/65536≤cost w x y := by
    rw [formula]
    exact (le_max_left ..).trans (le_max_right ..)
  have nn : 0≤cost w x y := (by linarith : 0≤2*x/65536).trans cover
  have small : micro q≤x/1048576 := NativeMemoryUnit.soft q p _ j ox
  have moved := NativeAssignedMountedProxyCharge.actual q p D delta seed inside delta.coe_nonneg guard epsilon ep a (proxy r) r.head launcher here.root here.container (cost w x y) nn paid
  have allowance : max (micro q) (2*epsilon*radius G (proxy r).site)≤cost w x y := by
    apply max_le
    · exact small.trans ((by linarith : x/1048576≤2*x/65536).trans cover)
    · change 2*epsilon*x≤cost w x y
      unfold epsilon;linarith
  rwa [max_eq_right allowance] at moved

end Charge
end UndirectedSSSP.NativeAssignedMountedOperational
