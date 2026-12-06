import NativeMemoryProxyCharge
import NativeMemoryActiveShort
import NativeMemoryAliasMotion
import NativeGraftNativeEntry
import NativeActivePayments

/-! Closed payment for the copied active-clock edge. The two endpoint
heights and any intervening compatible callback are paid from the real
radii. A backwards short reset is charged to the band's actual bottom. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftActiveCharge
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeCopiedReadyRows (Scope proxy)
open NativeBodyMemory (radius native)
open NativeMemoryJobs (Handle capacity roster scope)
open NativeMemoryCopies (old read)
open NativeMemoryOperating (currentRow)
open NativeMemoryRegistration (raw micro)
open NativeOldRegistration (base test)
open MemoryBands (Band advance)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (D : NativeMemoryJobs.Forest q.addresses.size)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "L" => raw q P D delta epsilon 0
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (micro q)
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

def fee (w a b : ℝ) := max ((w+a+b)/786432) (max (2*a/65536) (2*b/65536))

theorem working (shape : ∀i,OrderedCuts.Hierarchy (D.trees i)) (r : currentRow q D) (stored : r∈kept) (a : Handle q D)
    (fromReceipt : r.tail.role.role=.receipt) (slots : old r.launchSlot=old r.fromSlot)
    (launcher : proxy r∈roster q P D) (here : Scope T (L).placement a r)
    (j : Fin (G).bodyCount) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j) :
    test (fee ((E).get r.op.id).weight (radius G r.tail.site) (radius G r.head.site)) (clock a) (clock r.head)=true := by
  have ep : 0≤epsilon := by norm_num [epsilon]
  have baseEq : base (proxy r).role=base r.tail.role := by
    change (⟨r.tail.site,.sentinel⟩ : NativeRoles.Address N)=⟨r.tail.site,_⟩
    rw [fromReceipt]
  let x := (radius G r.tail.site:ℝ)
  let y := (radius G r.head.site:ℝ)
  let w := (((E).get r.op.id).weight:ℝ)
  have paid := NativeMemoryAliasMotion.actual q P D delta epsilon delta.coe_nonneg (by norm_num [NativeRadialCompiler.parameters])
    shape 0 r stored (proxy r) baseEq slots _ _
    (NativeMemoryOperating.allowance q P D delta epsilon ep (proxy r)) (NativeMemoryOperating.allowance q P D delta epsilon ep r.head)
  rw [NativeMemoryShort.work q P D r delta j ox oy] at paid
  change test (max ((delta:ℝ)*(w+x+y)) (max (2*epsilon*x) (2*epsilon*y))) (clock (proxy r)) (clock r.head)=true at paid
  have amount : max ((delta:ℝ)*(w+x+y)) (max (2*epsilon*x) (2*epsilon*y))=fee w x y := by
    unfold fee delta epsilon;push_cast;ring_nf
  rw [amount] at paid
  have xpos : 0≤x := NNReal.coe_nonneg _
  have cover : 2*x/65536≤fee w x y := (le_max_left ..).trans (le_max_right ..)
  have nn : 0≤fee w x y := (by linarith : 0≤2*x/65536).trans cover
  have small : micro q≤x/1048576 := NativeMemoryUnit.soft q P _ j ox
  have moved := NativeMemoryProxyCharge.actual q P D delta epsilon ep a (proxy r) r.head launcher here.root here.container (fee w x y) nn paid
  have allowance : max (micro q) (2*epsilon*radius G (proxy r).site)≤fee w x y := by
    apply max_le
    · exact small.trans ((by linarith : x/1048576≤2*x/65536).trans cover)
    · change 2*epsilon*x≤fee w x y
      unfold epsilon;linarith
  rwa [max_eq_right allowance] at moved

theorem short_fee {w x y bottom : ℝ} (short : w≤4*max x y) (drop : 2*x≤bottom)
    (window : y<2*bottom) (pos : 0≤bottom) : fee w x y≤bottom/16 := by
  unfold fee
  rcases le_total x y with h|h <;> simp only [max_eq_right h,max_eq_left h] at short
  all_goals exact max_le (by linarith) (max_le (by linarith) (by linarith))

end UndirectedSSSP.NativeGraftActiveCharge
