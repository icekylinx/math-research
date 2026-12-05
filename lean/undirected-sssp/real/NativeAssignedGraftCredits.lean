import NativeAssignedGraftSuffix
import NativeAssignedGraftIngress
import NativeAssignedGraftSoftArrival
/-! Correctness with independently prepared certified root itineraries.

 A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftCredits
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeCopiedRows (Copy)
open NativeCopiedBoundary (label)
open NativeMemoryProgram (program)
open NativePreparedQuotedObservations (Seen)
open NativeGraftHardArrival (PhysicalSender nonnegative)
open NativeCopiedReceipts (compiled Callback)
open NativeMemoryOperating (currentRow pointer)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeAssignedGraftChoice (Chosen actual)
open NativeGraftExteriorFees (Mode Donor Moved)
open NativeOldRegistration (base test)
open NativeRoles (Address Role)
open NativeFiberSelectedPaths (active path)
open NativeMemoryCopies (old)
open OriginalOutput (Incident)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => geometry q P
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => NativeAssignedGraftChoice.forest q limit
local notation "cfg" => NativeAssignedGraftChoice.configuration q limit
local notation "inside" => NativeAssignedMountedRows.mounted_root (NativeMemoryGraft.prices q delta) (NativeGraftedClocks.run q limit delta) positive
local notation "guard" => NativeAssignedCalibratedJobs.guard_ok N
local notation "ptr" => NativeAssignedMountedMotion.pointer q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon
variable (routing : NativeAssignedGraftChoice.Routing q limit)
local notation "K" => capacity q D
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "F" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "clock" => (cfg).family.clock
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T (P).guard) (L).placement (L).permits

open NativeAssignedGraftHardArrival (Sender)
variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D (cfg) routing compare
open NativeGraftPassivePaths (Witness)
open NativeAssignedGraftEntryPayment (Received)
open NativeBodyPaths (Seed Leg)
open RawRetirement (Protected)

open NativeAssignedGraftSenders (direct clone listed)
open NativeAssignedGraftSuffix (Begins)
open NativeDemandInduction (Outgoing)
open NativeGraftExteriorGrants (Allowed)
local notation "outgoing" => Outgoing (g:=G) (label q)
local notation "flag" => (NativeSoftBudgets.classifier G (label q)).low

structure Credit (pick : Address N→Fin K) (u v : Fin N) (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) where
  src : NativeRoles.Source N
  sender : Sender q limit routing compare pick u src
  eligible : src∈NativeRoles.externalSources T (P).guard u v ((E).get i).weight
  funded : Allowed q sender.mode (NativeRoles.attach E i u v edge src ⟨.entry,.write .receipt⟩)
    (label q u) sender.seen.record.1.key

abbrev Offers (pick : Address N→Fin K) (u : Fin N) (req : outgoing u) :=
  Nonempty (Credit q limit routing compare pick u req.head req.id req.edge)

structure Entrance (pick : Address N→Fin K) (j : Fin (G).bodyCount) (v : Fin N) where
  tail : Fin N
  id : Fin q.packed.size
  edge : Incident (OriginalRows.graph E) id tail ((E).get id).weight v
  tight : label q tail+((E).get id).weight=label q v
  outside : NativeBodyMemory.sameBody (G).owner.get tail v=false
  owner : (G).owner.get v=some j
  credit : Credit q limit routing compare pick tail v id edge

structure LowStation (pick : Address N→Fin K) (u : Fin N) where
  src : NativeRoles.Source N
  sender : Sender q limit routing compare pick u src
  kind : src=⟨.late,.direct ⟨u,.late⟩⟩ ∨ src=⟨.lateClone,.terminal ⟨u,.late⟩⟩
  mode : sender.mode=.low
  upper : sender.seen.record.1.key≤NativeSoftBudgets.lowLimit G (label q) u

variable {pick : Address q.addresses.size→Fin (capacity q (NativeAssignedGraftChoice.forest q limit))}
  {u v : Fin q.addresses.size} {j : Fin (geometry q (NativeRadialCompiler.parameters q.addresses.size)).bodyCount}

theorem Entrance.root (entry : Entrance q limit routing compare pick j v) (chosen : Chosen q limit pick) :
    Received q limit routing compare pick v := NativeAssignedGraftIngress.entry q limit routing compare chosen entry.id entry.edge entry.tight
      entry.outside j entry.owner entry.credit.sender entry.credit.eligible entry.credit.funded

theorem Entrance.exit (entry : Entrance q limit routing compare pick j v) (chosen : Chosen q limit pick) :
    NativeCopiedReceipts.Observed (compiled L) (NativePreparedQuotedAgenda.run q P D (cfg) routing compare).book
      (actual q limit pick ⟨v,.entry⟩) .exterior (label q v) :=
  NativeAssignedGraftIngress.exterior q limit routing compare chosen entry.id entry.edge entry.tight entry.outside j entry.owner entry.credit.sender entry.credit.eligible

theorem Entrance.fire (entry : Entrance q limit routing compare pick j v) (chosen : Chosen q limit pick)
    (r : Role) (mode : r=.sentinel ∨ r=.early ∨ r=.late) (b : Handle q D) (role : b.role=⟨v,r⟩)
    (slot : old b.slot=pick (base ⟨v,r⟩)) (on : (L).placement.live b=true) :
    ∃ev : O b,ev.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset ∧
      ∀ sample : O b,flag v=false ∨ r=.late → sample.record.2.direct b=some (label q v) :=
  NativeAssignedGraftSoftArrival.delivery q limit routing compare chosen entry.id entry.edge entry.tight entry.outside j entry.owner
    entry.credit.sender entry.credit.eligible r mode b role slot on entry.credit.funded

theorem Entrance.high (entry : Entrance q limit routing compare pick j v) (chosen : Chosen q limit pick) (high : flag v=false) :
    Begins q limit routing compare pick j v := by
  left
  intro b past named
  right
  obtain ⟨ev,upper,read⟩ := Entrance.fire q limit routing compare entry chosen .sentinel (.inl rfl) b named.1 named.2.1 ((NativeMemoryJobs.roster_exact q P D _).mp named.2.2.1).2
  exact ⟨ev,read ev (.inl high),upper.trans (NativeActivePayments.sentinel_le G (label q) (fun _ => past.bottom) v)⟩

theorem LowStation.begin_ (low : LowStation q limit routing compare pick u) (j : Fin (G).bodyCount) : Begins q limit routing compare pick j u := by
  right
  exact ⟨low.src,low.sender,by rcases low.kind with h|h <;> rw [h] <;> simp [NativeGraftInteriorOperations.sources],low.upper⟩

theorem LowStation.credit (low : LowStation q limit routing compare pick u) (soft : ((T).get u).hard=false) (req : outgoing u) : Offers q limit routing compare pick u req := by
  refine ⟨⟨low.src,low.sender,?_,.inl ?_⟩⟩
  · rcases low.kind with h|h
    · rw [h];exact NativeRoles.exterior_late_direct_source T (P).guard soft
    · rw [h];exact NativeRoles.exterior_late_terminal_source T (P).guard soft
  · rw [low.mode]
    have bound := low.upper
    change low.sender.seen.record.1.key≤(label q u:ℝ)+2*((T).get u).radius/64 at bound
    change low.sender.seen.record.1.key≤(label q u:ℝ)+((T).get u).radius/32
    linarith

def Terminal (pick : Address N→Fin K) (v : Fin N) (r c : Role) :=
  let a := actual q limit pick ⟨v,r⟩
  ∃event : O a,event.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset ∧
    (event.record.2.direct a=some (label q v) ∨ ∃t,Witness q (.mounted limit) pick ⟨v,c⟩ t ∧ t∈roster q P D ∧ event.record.2.bank.done t=some (label q v))

theorem offer (choose : Chosen q limit pick) (owned : (G).owner.get u=some j) (req : outgoing u)
    (terminal : ∀r c : Role, (r=.early ∧ c=.earlyClone) ∨ (r=.late ∧ c=.lateClone) → Terminal q limit routing compare pick u r c) :
    Offers q limit routing compare pick u req := by
  have soft := NativeMemoryShort.owner_soft q P u j owned
  let ok := NativeRoles.earlyEligible T (P).guard u req.head ((E).get req.id).weight
  cases enabled : ok with
  | true =>
    obtain ⟨event,upper,read|⟨t,valid,on,raw⟩⟩ := terminal .early .earlyClone (.inl ⟨rfl,rfl⟩)
    · let sender := direct q limit routing compare choose u .early .high (.inl rfl)
        (by simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,soft]) rfl (fun _ => soft) (by intro h;cases h) event read
      exact ⟨⟨_,sender,by simp [NativeRoles.externalSources,soft];exact .inr (.inr ⟨by simpa [ok] using enabled,.inl rfl⟩),.inl (by
        change event.record.1.key≤(label q u:ℝ)+((T).get u).radius-8*((T).get u).envelope.beta
        change event.record.1.key≤(label q u:ℝ)+(((T).get u).radius-8*((T).get u).envelope.beta) at upper;linarith)⟩⟩
    · let sender := clone q limit routing compare choose u .early .earlyClone .high (.inr rfl)
        (by simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,soft]) rfl rfl (fun _ => soft) (by intro h;cases h) event t valid on raw
      exact ⟨⟨_,sender,NativeRoles.exterior_early_terminal_source T (P).guard soft enabled,.inl (by
        change event.record.1.key≤(label q u:ℝ)+((T).get u).radius-8*((T).get u).envelope.beta
        change event.record.1.key≤(label q u:ℝ)+(((T).get u).radius-8*((T).get u).envelope.beta) at upper;linarith)⟩⟩
  | false =>
    obtain ⟨event,upper,read⟩ := terminal .late .lateClone (.inr ⟨rfl,rfl⟩)
    have caps := (NativeBaseHigh.paper_caps q u j owned).beta
    have coarsen : event.record.1.key≤(label q u:ℝ)+2*((T).get u).radius := by
      change event.record.1.key≤(label q u:ℝ)+(((T).get u).radius+16*((T).get u).envelope.beta) at upper
      change ((T).get u).envelope.beta≤2*((T).get u).radius/1048576 at caps
      linarith [((T).get u).radius.coe_nonneg]
    rcases read with raw|⟨t,valid,on,raw⟩
    · let sender := direct q limit routing compare choose u .late .low (.inl rfl)
        (by simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,soft]) rfl (fun _ => soft) (by intro h;cases h) event raw
      exact ⟨⟨_,sender,NativeRoles.exterior_late_direct_source T (P).guard soft,.inr ⟨rfl,enabled,coarsen⟩⟩⟩
    · let sender := clone q limit routing compare choose u .late .lateClone .low (.inr rfl)
        (by simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,soft]) rfl rfl (fun _ => soft) (by intro h;cases h) event t valid on raw
      exact ⟨⟨_,sender,NativeRoles.exterior_late_terminal_source T (P).guard soft,.inr ⟨rfl,enabled,coarsen⟩⟩⟩

end UndirectedSSSP.NativeAssignedGraftCredits
