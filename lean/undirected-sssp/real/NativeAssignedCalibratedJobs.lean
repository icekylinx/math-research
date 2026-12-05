import NativeAssignedPromotedSourceBills
import NativeAssignedPacketHosts

/-! The calibrated two-pass memory jobs use the hard source's actual
zero slot, the radial compiler's guard, and its genuine positive micro
width. The original certificate forest always has at least one stored
root because the quotient has a source. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedCalibratedJobs
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity Handle)
open NativeGraftInnerSources (Shape)
open NativeSoftBodyPacketSites (Packet)
open NativeGraftPacketHosts (host)
open NativeRetimeMixedService (Offer adjacent buckets)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q

theorem roots : (D).fallback.tree<(D).count := by
  have positive : 0<q.addresses.size := Nat.zero_lt_of_lt q.source.isLt
  let v : NativeWideDefining.Vertex q := ⟨0,by omega⟩
  obtain ⟨i,_,_⟩ := f.find v
  exact Nat.zero_lt_of_lt i.isLt

theorem guard_ok (size : Nat) : 1≤(NativeRadialCompiler.parameters size).guard := by norm_num [NativeRadialCompiler.parameters]

variable (δ : ℝ≥0) (η : ℝ)
local notation "good" => roots out eps C cp
local notation "large" => guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "frame" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "posted" => NativeAssignedPromotedJobs.program q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "state" => NativeGraftCombinedRoster.state (NativeGraftPhysicalRouter.canonical q limit ε)

def program := posted

theorem covers (a : Handle q D) (on : NativeMemoryJobs.enabled q P D a=true) (real : NativeBaseJobs.real T a.role=true) :
    NativeCopiedAdmission.Covers (program out eps C cp δ η) a :=
  NativeAssignedPromotedJobs.covers q P D δ seed good δ.coe_nonneg large η micro np a on real

variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativePreplacementGraft.build C cp out eps))))
local notation "fare" => fun a b => (adjacent base (buckets offers) a b).amount

theorem packet (i : Fin f.roots.size) (pkt : Packet (NativeLaneAnchors.tree micro ((first).trees i.val))) :
    ∃r,∃t : Shape q,(state).trees.get r=some t ∧
      NativeMixedFrameBoundaries.packetCost fare (frame i.val) (label i) pkt≤
        (2*(t.links.map (fun e => (e.id:ℝ))).sum)/(host pkt).height :=
  NativeAssignedPromotedSourceBills.actual out eps C cp δ seed good δ.coe_nonneg large η micro np offers i pkt

end UndirectedSSSP.NativeAssignedCalibratedJobs
