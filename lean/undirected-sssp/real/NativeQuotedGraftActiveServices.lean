import NativeQuotedRouting
import NativeQuotedGraftRetired
import NativeQuotedGraftSharedCatchup
import NativeGraftActiveLeg
/-! Correctness with independently prepared certified root itineraries.

 Physical service of a backward-selected sentinel. The active bound
is evaluated with its actual memory, while the independently selected
passive ticket is ready in the serving callback's real pre-bank. -/
noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeQuotedGraftActiveServices
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeMemoryCopies (old bottom)
open NativeMemoryProgram (program)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftLowClocks (Chosen actual)
open NativeQuotedGraftEntryPayment (Received)
open NativeGraftPassivePaths (Witness)
open NativeQuotedObservations (Seen)
open NativeCopiedReceipts (compiled)
open NativeCopiedBoundary (label)
open NativeRoles (Address)
open NativeOldRegistration (test base)
open NativeBodyMemory (radius)
open NativeBodyPaths (Seed Leg)
open RawRetirement (Protected)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "D" => NativeGraftWords.forest q limit delta positive
variable (routing : NativeQuotedRouting.Family q (NativeRadialCompiler.parameters q.addresses.size)
  (NativeGraftWords.forest q limit delta positive) delta epsilon 0)
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (NativeMemoryRegistration.micro q)
local notation "scope" => NativeMemoryJobs.scope q P D delta epsilon

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D delta epsilon 0 routing compare

def Served (pick : Address N→Fin K) (j : Fin (G).bodyCount) (y : Handle q D) (bound : ℝ) : Prop :=
  ∃(c : Handle q D) (x : O c) (t : Handle q D),
    c∈roster q P D ∧ (G).owner.get c.site=some j ∧ c.role.role=.sentinel ∧
    (clock c).tree=(clock y).tree ∧ scope c=scope y ∧ x.record.1.key≤bound ∧
    Witness q limit pick ⟨y.site,.receipt⟩ t ∧ t∈roster q P D ∧ x.record.2.bank.done t=some (label q y.site)

theorem own {pick : Address N→Fin K} (choose : Chosen q limit pick) {start : Fin N} (root : Received q limit routing compare pick start)
    (j : Fin (G).bodyCount) (b : Handle q D) (named : b.role.role=.sentinel) (slot : old b.slot=pick ⟨b.site,.sentinel⟩)
    (listed : b∈roster q P D) (owner : (G).owner.get b.site=some j) (high : (NativeSoftBudgets.classifier G (label q)).low b.site=false)
    (walk : Protected (Seed start) (Leg G j) ⟨b.site,.receipt⟩) (x : O b) (bound : ℝ) (due : x.record.1.key≤bound) :
    Served q limit routing compare pick j b bound := by
  obtain ⟨⟨v,r⟩,z⟩ := b
  change r=.sentinel at named;subst r
  obtain ⟨seed,entry,donor,writer,written,paid⟩ := root
  obtain ⟨u,_,valid,on,done_⟩ := NativeQuotedGraftRetired.actual q limit routing compare choose.2.2.1 writer _ seed entry written paid j
    v owner .receipt .sentinel walk z slot (.inl ⟨.inl ⟨rfl,rfl⟩,high⟩) x listed
  exact ⟨_,x,_,listed,owner,rfl,rfl,rfl,due,valid,on,done_⟩

end UndirectedSSSP.NativeQuotedGraftActiveServices
