import NativeAssignedCalibratedJobs
import NativeAssignedMixedRouting
import NativeMixedRootIncome

/-! Compile a calibrated assigned/promoted job's normalized recursive
program from its own mixed prefix sheets and named physical leaf tape.
Its installation is successful and its scale allowance is bounded by
the actual physical seams and packet purchases of this same job. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedMixedProgram
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity Handle)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeAssignedMixedRouting (quotes metric)
open NativePhysicalReserveTable (spare reserve)
open NativeMixedFrameBoundaries (bridges packets packetCost)
open NativeSoftBodyPacketSites (Packet)
open NativeAdjacentAllowance (bill)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "frame" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "layout" => NativeAssignedCalibratedJobs.program out eps C cp δ η
local notation "source" => (layout).source
variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativePreplacementGraft.build C cp out eps))))
local notation "qts" => quotes Y T source base offers
local notation "dist" => metric Y T source base offers
local notation "fare" => fun a b => (adjacent base (buckets offers) a b).amount
variable (i : Fin f.roots.size)
local notation "size" => (Y).trees i.val
local notation "names" => label i
local notation "paid" => fun a b => (qts i a b).amount
local notation "roads" => fun a b => (qts i a b).leg
local notation "positive" => (Y).widths i

theorem hierarchy : OrderedCuts.Hierarchy size := by
  apply (frame i.val).ordered
  apply NativeLaneAnchors.ordered
  change OrderedCuts.Hierarchy ((first).trees i.val)
  rw [NativeAssignedRegularExecution.installed]
  exact (NativeAssignedRegularForest.frame D (NativeFiberJobs.source q seed) (NativeGroupedSolve.geometry q P)
    δ (P).guard good δ.coe_nonneg large i.val).ordered ((D).shapes i)

local notation "shape" => hierarchy out eps C cp δ η i
local notation "newTree" => NativeRetimePayment.tree 2 (by decide) (NativeAdjacentRetime.metric paid size positive names)
local notation "widths" => NativeAdjacentPhysicalPlan.widths paid size positive shape names
local notation "tape" => NativeColdLeaves.names size names
local notation "stores" => NativeCappedPrepared.packets source (spare roads size names) roads (reserve roads size names) tape newTree widths

def prepare := NativeColdBuild.build stores (reserve roads size names) tape newTree widths

theorem built : ∃code,prepare out eps C cp δ η offers i=some code ∧ NativeCappedGridResidency.Normal code.depth code.program none := by
  exact NativeAdjacentPhysicalPlan.compiled paid (dist i) (NativeRetimeMixedService.triangle _ _) roads
    (fun a b => (qts i a b).priced) size positive shape names (NativeAssignedMixedRouting.agrees Y T source base offers i)
    (NativeColdLeaves.width size) tape source (Nat.le_of_lt Nat.lt_log2_self)

def compile := (prepare out eps C cp δ η offers i).get (Option.isSome_iff_exists.mpr
  (let ⟨code,found,_⟩ := built out eps C cp δ η offers i;⟨code,found⟩))

theorem normal : NativeCappedGridResidency.Normal (compile out eps C cp δ η offers i).depth
    (compile out eps C cp δ η offers i).program none := by
  obtain ⟨code,found,ok⟩ := built out eps C cp δ η offers i
  have same : some (compile out eps C cp δ η offers i)=some code := (Option.some_get _).trans found
  exact Option.some.inj same ▸ ok

def allowance := NativeScaleClocks.allowance none (NativeScaleMass.native 2 (by decide) (NativeAdjacentRetime.metric paid size positive names))

theorem measured : allowance out eps C cp δ η offers i≤11*(rank.lpack size:ℝ)+8*(bridges fare (frame i.val) names+
    ((packets _).map (packetCost fare (frame i.val) names)).sum) := by
  have funds := NativeAdjacentAllowance.actual paid size positive shape names
  have read := NativeAssignedMixedRouting.bill Y T source base offers i
  have pieces := NativeMixedFrameBoundaries.split fare (frame i.val) names
  exact funds.trans_eq (congrArg (fun v : ℝ => 11*(rank.lpack size:ℝ)+8*v) (read.trans pieces))

local notation "code" => compile out eps C cp δ η offers i
local notation "tour" => NativeAssignedPromotedSourceBills.traversal out eps C cp δ seed good δ.coe_nonneg large η micro i

theorem credit : NativeCappedRecursiveCredit.budget (code).depth (code).program≤
    4*rank.lpack size+6*allowance out eps C cp δ η offers i := by
  apply NativeMixedRootIncome.program (qts i) (dist i) (NativeRetimeMixedService.triangle _ _) size positive shape names source
    (NativeAssignedMixedRouting.agrees Y T source base offers i)
  exact (Option.some_get _).symm

theorem charged : NativeCappedRecursiveCredit.budget (code).depth (code).program≤
    70*(rank.lpack size:ℝ)+48*(bridges fare (frame i.val) names+((packets _).map tour).sum) := by
  have costs : ((packets _).map (packetCost fare (frame i.val) names)).sum≤((packets _).map tour).sum :=
    List.sum_le_sum (fun pkt _ => NativeAssignedPromotedSourceBills.paid_traversal out eps C cp δ seed good δ.coe_nonneg large η micro np offers i pkt)
  have funds := credit out eps C cp δ η offers i
  have charge := measured out eps C cp δ η offers i
  linarith only [funds,charge,costs]

end UndirectedSSSP.NativeAssignedMixedProgram
