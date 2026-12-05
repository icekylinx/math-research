import NativeAssignedGraftHighExit
import NativeAssignedGraftSenders
/-! Correctness with independently prepared certified root itineraries.

 Physical service of a backward-selected sentinel. The active bound
is evaluated with its actual memory, while the independently selected
passive ticket is ready in the serving callback's real pre-bank. -/
noncomputable section
set_option maxHeartbeats 4200000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftSuffix
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeMemoryCopies (old bottom)
open NativeMemoryProgram (program)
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
local notation "ptr" => NativeAssignedMountedMotion.pointer q P D delta 0 (inside) delta.coe_nonneg (guard) epsilon
variable (routing : NativeAssignedGraftChoice.Routing q limit)
local notation "K" => capacity q D
local notation "L" => NativeAssignedGraftChoice.layout q limit
local notation "clock" => (cfg).family.clock
local notation "scope" => (cfg).family.scope

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D (cfg) routing compare

open NativeAssignedGraftActiveServices (Served)
open NativeCopiedReadyRows (Scope proxy)
open NativeBodyMemory (native)
open NativeMemoryCopies (read)
open NativeMemoryOperating (currentRow)
open MemoryBands (Band advance)
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "kept" => NativeCopiedRows.register ops (L).placement (L).permits

open NativeGraftBackwardsLanes (Named long)
open OriginalOutput (Incident)
open NativeAssignedGraftHighHop (price)
open NativeSoftDemand (HighRun)
open OriginalOutput (Walk OriginalWalk IsDistance)
open NativeGraftBackwardsLanes (preceding)

open NativeAssignedGraftHighExit (Starts)
open NativeAssignedGraftHardArrival (Sender)
open NativeGraftSoftTargets (real)
open NativeBodyPaths (IsDonor IsTerminalClone)
open NativeRoles (Role)

def Begins (pick : Address N→Fin K) (j : Fin (G).bodyCount) (u : Fin N) :=
  Starts q limit routing compare pick j u ∨ ∃(src : NativeRoles.Source N) (supply : Sender q limit routing compare pick u src),
    src∈NativeGraftInteriorOperations.sources u ∧ supply.seen.record.1.key≤NativeSoftBudgets.lowLimit G (label q) u

theorem hop {pick : Address N→Fin K} (choose : Chosen q limit pick) {start : Fin N}
    (root : Received q limit routing compare pick start) (j : Fin (G).bodyCount) {u v : Fin N}
    (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v)
    (tight : label q u+((E).get i).weight=label q v) (ox : (G).owner.get u=some j) (oy : (G).owner.get v=some j)
    (high : (NativeSoftBudgets.classifier G (label q)).low v=false) (walk : Protected (Seed start) (Leg G j) ⟨v,.receipt⟩)
    (prev : Begins q limit routing compare pick j u) : Starts q limit routing compare pick j v := by
  intro b past dest
  left
  rcases prev with begin_|⟨src,supply,registered,due⟩
  · obtain ⟨next,own,a,named⟩ := preceding q (.mounted limit) (NativeAssignedGraftChoice.legacy q limit choose) u v ((E).get i).weight j ox oy b past dest
    rcases begin_ a _ named with previous|⟨event,raw,due⟩
    · exact NativeAssignedGraftHighHop.actual q limit routing compare choose root j i edge tight ox oy high walk a b past next own dest named previous
    · exact NativeAssignedGraftFirstHop.actual q limit routing compare choose root j i edge tight ox oy high walk a b past next own dest named event raw due
  · have live := ((NativeMemoryJobs.roster_exact q P D b).mp dest.2.2.1).2
    obtain ⟨event,upper⟩ := NativeAssignedGraftLowExit.actual q limit routing compare choose i edge tight j ox oy supply registered due
      .sentinel (.inl rfl) b dest.1 dest.2.1 live
    have cap := NativeActivePayments.sentinel_le G (label q) (fun _ => past.bottom) v
    have site : b.site=v := congrArg Address.site dest.1
    exact NativeAssignedGraftActiveServices.own q limit routing compare choose root j b (congrArg Address.role dest.1)
      (site ▸ dest.2.1) dest.2.2.1 (site ▸ oy) (site ▸ high) (site ▸ walk) event _ (upper.trans cap)

theorem prefixes {a u v : Fin N} {i : Fin q.packed.size} {d w : ℝ≥0} {permit : Fin N→Fin q.packed.size→Fin N→Prop}
    (prev : Walk (OriginalRows.graph E) permit a u d) (edge : Incident (OriginalRows.graph E) i u w v)
    (tight : label q a+(d+w)=label q v) : label q a+d=label q u ∧ label q u+w=label q v ∧ ((E).get i).weight=w := by
  have last : OriginalWalk (OriginalRows.graph E) u v w := by
    simpa only [zero_add] using (show OriginalWalk (OriginalRows.graph E) u v (0+w) from .snoc .nil edge trivial)
  have endBest : IsDistance (OriginalRows.graph E) q.source v ((label q a+d)+w) := by rw [add_assoc,tight];exact NativeCopiedBoundary.metric q v
  have before := BodyAssembly.shortest_prefix ((NativeCopiedBoundary.metric q a).1.append prev.forget) last endBest
  have exactPrice := le_antisymm (before.2 _ (NativeCopiedBoundary.metric q u).1) ((NativeCopiedBoundary.metric q u).2 _ before.1)
  obtain ⟨e,stored,wt,_⟩ := edge
  exact ⟨exactPrice,by rw [←exactPrice,add_assoc,tight],(congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans wt⟩

def Chain (start : Fin N) (j : Fin (G).bodyCount) (u : Fin N) :=
  ∃r : Role,IsDonor r ∧ Protected (Seed start) (Leg G j) ⟨u,r⟩

private theorem extend {start u v : Fin N} {j : Fin (G).bodyCount} {i : Fin q.packed.size} {w : ℝ≥0}
    (chain : Chain q start j u) (edge : Incident (OriginalRows.graph E) i u w v)
    (ox : NativeBodyPaths.BodySite G j u) (oy : NativeBodyPaths.BodySite G j v) (tight : label q u+w=label q v)
    (r : Role) (mode : NativeBodyPaths.IsReceipt r) : Protected (Seed start) (Leg G j) ⟨v,r⟩ := by
  obtain ⟨t,kind,walk⟩ := chain
  exact .step walk ⟨ox,oy,kind,mode,⟨i,edge⟩,label q u,NativeCopiedBoundary.metric q u,tight ▸ NativeCopiedBoundary.metric q v⟩

theorem run {pick : Address N→Fin K} (choose : Chosen q limit pick) {start a v : Fin N} (root : Received q limit routing compare pick start)
    (j : Fin (G).bodyCount) (initial : Begins q limit routing compare pick j a) (chain : Chain q start j a) {d : ℝ≥0}
    (route : HighRun G (NativeSoftBudgets.classifier G (label q)).low j a v d) (tight : label q a+d=label q v) :
    Chain q start j v ∧ Begins q limit routing compare pick j v := by
  induction route with
  | nil => exact ⟨chain,initial⟩
  | @snoc x y len w i prev edge inside ih =>
    obtain ⟨atX,dist,weight⟩ := prefixes q prev edge tight
    obtain ⟨path,fires⟩ := ih atX
    have end_ := extend q path edge inside.1 inside.2.1 dist .receipt (.inl rfl)
    refine ⟨⟨.receipt,.inr rfl,end_⟩,.inl ?_⟩
    exact hop q limit routing compare choose root j i (weight ▸ edge) (weight ▸ dist)
      (by simpa only [NativeRoles.table_read] using inside.1.2) (by simpa only [NativeRoles.table_read] using inside.2.1.2)
      inside.2.2 end_ fires

theorem terminal {pick : Address N→Fin K} (choose : Chosen q limit pick) {start a v : Fin N} (root : Received q limit routing compare pick start)
    (j : Fin (G).bodyCount) (initial : Begins q limit routing compare pick j a) (chain : Chain q start j a) {d : ℝ≥0}
    (route : HighRun G (NativeSoftBudgets.classifier G (label q)).low j a v d) (tight : label q a+d=label q v)
    (nz : 0<d) (r clone : Role) (mode : (r=.early ∧ clone=.earlyClone) ∨ (r=.late ∧ clone=.lateClone)) :
    let b := actual q limit pick ⟨v,r⟩
    ∃(ev : O b) (t : Handle q D),ev.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset ∧
      Witness q (.mounted limit) pick ⟨v,clone⟩ t ∧ t∈roster q P D ∧ ev.record.2.bank.done t=some (label q v) := by
  intro b
  cases route with
  | nil => exact (lt_irrefl _ nz).elim
  | @snoc u v d w i prev edge inside =>
    obtain ⟨atU,dist,weight⟩ := prefixes q prev edge tight
    obtain ⟨path,fires⟩ := run q limit routing compare choose root j initial chain prev atU
    have uOwn : (G).owner.get u=some j := by simpa only [NativeRoles.table_read] using inside.1.2
    have vOwn : (G).owner.get v=some j := by simpa only [NativeRoles.table_read] using inside.2.1.2
    have role : r=.early ∨ r=.late := mode.imp And.left And.left
    have isReal : NativeBaseJobs.real T ⟨v,r⟩=true := by rcases role with rfl|rfl <;> simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,inside.2.1.1]
    have pathC := extend q path edge inside.1 inside.2.1 dist clone (.inr (mode.imp And.right And.right))
    have event : ∃ev : O b,ev.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,r⟩).offset := by
      rcases fires with active_|⟨src,supply,reg,due⟩
      · exact NativeAssignedGraftHighExit.actual q limit routing compare choose j i (weight ▸ edge) (weight ▸ dist) uOwn vOwn active_ r role
      · exact NativeAssignedGraftLowExit.actual q limit routing compare choose i (weight ▸ edge) (weight ▸ dist) j uOwn vOwn supply reg due
          r (.inr role) b rfl (NativeMemoryCopies.old_pack ..) (NativeAssignedGraftChoice.live q limit choose _)
    obtain ⟨ev,upper⟩ := event
    have cloneAt : base ⟨v,clone⟩=base ⟨v,r⟩ := by rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    obtain ⟨t,ok,on,raw⟩ := NativeAssignedGraftSenders.retired q limit routing compare choose root v j vOwn r clone isReal cloneAt
      (by rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact .inl ⟨.inr ⟨rfl,rfl⟩,inside.2.2⟩;exact .inr ⟨rfl,rfl⟩) pathC ev
    exact ⟨ev,t,upper,ok,on,raw⟩

end UndirectedSSSP.NativeAssignedGraftSuffix
