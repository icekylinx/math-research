import NativeAssignedGraftRetired

/-! A served active handle belongs to the actual configured observation
archive and carries a genuinely retired receipt in that same before-bank. -/
noncomputable section
set_option maxHeartbeats 2800000
set_option Elab.async false
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedGraftActiveServices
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
variable (routing : NativeAssignedGraftChoice.Routing q limit)
local notation "K" => capacity q D
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "clock" => (cfg).family.clock
local notation "scope" => (cfg).family.scope

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D (cfg) routing compare

def Served (pick : Address N→Fin K) (j : Fin (G).bodyCount) (y : Handle q D) (bound : ℝ) : Prop :=
  ∃(c : Handle q D) (x : O c) (t : Handle q D),
    c∈roster q P D ∧ (G).owner.get c.site=some j ∧ c.role.role=.sentinel ∧
    (clock c).tree=(clock y).tree ∧ scope c=scope y ∧ x.record.1.key≤bound ∧
    Witness q (.mounted limit) pick ⟨y.site,.receipt⟩ t ∧ t∈roster q P D ∧ x.record.2.bank.done t=some (label q y.site)

theorem own {pick : Address N→Fin K} (choose : Chosen q limit pick) {start : Fin N} (root : Received q limit routing compare pick start)
    (j : Fin (G).bodyCount) (b : Handle q D) (named : b.role.role=.sentinel) (slot : old b.slot=pick ⟨b.site,.sentinel⟩)
    (listed : b∈roster q P D) (owner : (G).owner.get b.site=some j) (high : (NativeSoftBudgets.classifier G (label q)).low b.site=false)
    (walk : Protected (Seed start) (Leg G j) ⟨b.site,.receipt⟩) (x : O b) (bound : ℝ) (due : x.record.1.key≤bound) :
    Served q limit routing compare pick j b bound := by
  obtain ⟨⟨v,r⟩,z⟩ := b
  change r=.sentinel at named;subst r
  obtain ⟨seed,entry,donor,writer,written,paid⟩ := root
  obtain ⟨u,_,valid,on,done_⟩ := NativeAssignedGraftRetired.actual q limit routing compare choose writer _ seed entry written paid j
    v owner .receipt .sentinel walk z slot (.inl ⟨.inl ⟨rfl,rfl⟩,high⟩) x listed
  exact ⟨_,x,_,listed,owner,rfl,rfl,rfl,due,valid,on,done_⟩

end UndirectedSSSP.NativeAssignedGraftActiveServices
