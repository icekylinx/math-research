import NativeAssignedGraftCredits
import NativeAssignedGraftLowClocks
/-! Correctness with independently prepared certified root itineraries.

 A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftBody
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

open NativeAssignedGraftCredits (Entrance Credit Offers LowStation Terminal)
open NativeAssignedGraftSuffix (Chain)
open NativeBodyPaths (BodySite BodyWalk)
open NativeSoftDemand (HighRun)
open NativeShortestDependencies (Crossing height)
open OriginalOutput (OriginalWalk Walk IsDistance)

def Honest (pick : Address N→Fin K) (u : Fin N) :=
  let a := actual q limit pick ⟨u,.hard⟩
  ∃ seen : O a, seen.record.2.direct a=some (label q u) ∧ seen.record.1.key=(label q u:ℝ)

theorem owners (u : Fin N) : (G).owner.get u=none ↔ (G).stage.hard.get u=true :=
  NativeGeometryWords.owners_exact (NativeGroupedSolve.prepared q P) (NativeGroupedSolve.positive q)
    (P).blockPositive (P).half (P).halfPositive (P).candidate (P).comparable (P).guard (P).envelopeDenominator (P).floor u

theorem source_owner : (G).owner.get q.source=none := (owners q _).mpr
  (HardeningPipeline.source_hard (NativeGroupedSolve.prepared q P) (NativeGroupedSolve.positive q)
    (P).blockPositive (P).half (P).halfPositive (P).candidate (P).comparable (P).guard)

theorem site {u : Fin N} {j : Fin (G).bodyCount} (owned : (G).owner.get u=some j) : BodySite G j u :=
  ⟨NativeMemoryShort.owner_soft q P u j owned,by simpa only [NativeRoles.table_read] using owned⟩

theorem zero_end {allowed : Fin N→Fin q.packed.size→Fin N→Prop} {x y : Fin N} {w : ℝ≥0}
    (route : Walk (OriginalRows.graph E) allowed x y w) (zero : w=0) : x=y := by
  cases route with
  | nil => rfl
  | @snoc u v a z i prev edge _ =>
    obtain ⟨e,stored,eq,_⟩ := edge
    have weight := (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans eq
    have pos : 0<((E).get i).weight := by simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
    exact (pos.ne' (weight.trans (add_eq_zero.mp zero).2)).elim

theorem interior {v : Fin N} {j : Fin (G).bodyCount} (c : Crossing G (label q) j v) : BodyWalk G j c.head v c.rest := by
  have lift {x y : Fin N} {d : ℝ≥0}
      (route : Walk (OriginalRows.graph E) (fun a _ b => (G).owner.get a=some j ∧ (G).owner.get b=some j) x y d) : BodyWalk G j x y d := by
    induction route with
    | nil => exact .nil
    | snoc _ edge h ih => exact .snoc ih edge ⟨site q h.1,site q h.2⟩
  exact lift c.suffix

theorem low {pick : Address N→Fin K} (choose : Chosen q limit pick) {j : Fin (G).bodyCount} {start x : Fin N}
    (entry : Entrance q limit routing compare pick j start) (ox : (G).owner.get x=some j)
    {d : ℝ≥0} (before : BodyWalk G j start x d) (tight : label q start+d=label q x)
    (atLow : flag x=true) (host : Honest q limit routing compare pick (NativeSoftDemand.Host G x)) :
    Nonempty (LowStation q limit routing compare pick x) := by
  obtain ⟨h,raw,key⟩ := host
  obtain ⟨ev,upper⟩ := NativeAssignedGraftLowClocks.low q limit routing compare choose x j ox atLow h raw key.le
  have soft := NativeMemoryShort.owner_soft q P x j ox
  have real := NativeBaseSoftClocks.late_real (q:=q) (params:=P) soft
  by_cases zero : d=0
  · obtain rfl := zero_end q before zero
    obtain ⟨_,_,read⟩ := Entrance.fire q limit routing compare entry choose .late (.inr (.inr rfl)) _ rfl (NativeMemoryCopies.old_pack ..) (NativeAssignedGraftChoice.live q limit choose _)
    let sender := direct q limit routing compare choose start .late .low (.inl rfl) real rfl (fun _ => soft) (by intro h;cases h) ev (read ev (.inr rfl))
    exact ⟨⟨_,sender,.inl rfl,rfl,upper⟩⟩
  · have best : IsDistance (OriginalRows.graph E) q.source x (label q start+d) := tight ▸ NativeCopiedBoundary.metric q x
    have path := NativeBodyPaths.terminal_prefix (NativeCopiedBoundary.metric q start).1 before (lt_of_le_of_ne zero_le (Ne.symm zero)) best
      (clone:=.lateClone) (.inr rfl)
    obtain ⟨t,valid,on,done_⟩ := NativeAssignedGraftSenders.retired q limit routing compare choose (Entrance.root q limit routing compare entry choose) x j ox .late .lateClone real rfl (.inr ⟨rfl,rfl⟩) path ev
    let sender := clone q limit routing compare choose x .late .lateClone .low (.inr rfl) real rfl rfl (fun _ => soft) (by intro h;cases h) ev t valid on done_
    exact ⟨⟨_,sender,.inr rfl,rfl,upper⟩⟩

theorem served {pick : Address N→Fin K} (choose : Chosen q limit pick) {v : Fin N} {j : Fin (G).bodyCount}
    (owned : (G).owner.get v=some j) (req : outgoing v) (cross : Crossing G (label q) j v)
    (entry : Entrance q limit routing compare pick j cross.head)
    (prior : ∀u, (G).owner.get u=none → height G (label q) u<height G (label q) v → Honest q limit routing compare pick u) :
    Offers q limit routing compare pick v req := by
  let start := cross.head
  have walk := interior q cross
  have root := Entrance.root q limit routing compare entry choose
  have first : Chain q start j start := ⟨.entry,.inl rfl,.entry rfl⟩
  have finish {a : Fin N} {d : ℝ≥0} (run : HighRun G (flag) j a v d) (tight : label q a+d=label q v) (nz : 0<d)
      (chain : Chain q start j a) (begun : Begins q limit routing compare pick j a) : Offers q limit routing compare pick v req := by
    apply NativeAssignedGraftCredits.offer q limit routing compare choose owned req
    intro r c mode
    obtain ⟨ev,t,upper,witness,on,read⟩ := NativeAssignedGraftSuffix.terminal q limit routing compare choose root j begun chain run tight nz r c mode
    exact ⟨ev,upper,.inr ⟨t,witness,on,read⟩⟩
  rcases NativeSoftDemand.split_last_low (flag) (site q cross.inside) walk with ⟨high,route⟩|⟨x,a,b,inside,atLow,before,after,total⟩
  · by_cases zero : cross.rest=0
    · have eq := zero_end q route zero
      apply NativeAssignedGraftCredits.offer q limit routing compare choose owned req
      intro r c mode
      have tag : r=.early ∨ r=.late := mode.imp And.left And.left
      have receipt (r : Role) (tag : r=.early ∨ r=.late) :
          let h := actual q limit pick ⟨cross.head,r⟩
          ∃ ev : O h,ev.record.1.key≤(label q cross.head:ℝ)+(NativeRoles.phase T ⟨cross.head,r⟩).offset ∧ ev.record.2.direct h=some (label q cross.head) := by
        obtain ⟨ev,up,read⟩ := Entrance.fire q limit routing compare entry choose r (.inr tag) _ rfl (NativeMemoryCopies.old_pack ..) (NativeAssignedGraftChoice.live q limit choose _)
        exact ⟨ev,up,read ev (.inl high)⟩
      obtain ⟨ev,up,read⟩ := receipt r tag
      have temp : Terminal q limit routing compare pick cross.head r c := ⟨ev,up,.inl read⟩
      exact eq ▸ temp
    · exact finish route cross.length (lt_of_le_of_ne zero_le (Ne.symm zero)) first (Entrance.high q limit routing compare entry choose high)
  · have ox : (G).owner.get x=some j := by simpa only [NativeRoles.table_read] using inside.2
    have host := NativeSoftDemand.last_low_host (label q) (NativeCopiedBoundary.metric q) (NativeSoftBudgets.classifier G (label q))
      (owners q) (NativeGroupedSolve.positive q) cross inside atLow before after total prior
    have endBest : IsDistance (OriginalRows.graph E) q.source v ((label q start+a)+b) := by
      rw [add_assoc,total,show label q start+cross.rest=label q v from cross.length];exact NativeCopiedBoundary.metric q v
    have atX := BodyAssembly.shortest_prefix ((NativeCopiedBoundary.metric q start).1.append before.forget) after.forget endBest
    have exactX := le_antisymm (atX.2 _ (NativeCopiedBoundary.metric q x).1) ((NativeCopiedBoundary.metric q x).2 _ atX.1)
    have exactEnd : label q x+b=label q v := by rw [←exactX,add_assoc,total];exact cross.length
    obtain ⟨station⟩ := low q limit routing compare choose entry ox before exactX atLow host
    by_cases zero : b=0
    · obtain rfl := zero_end q after zero
      exact LowStation.credit q limit routing compare station (NativeMemoryShort.owner_soft q P _ j owned) req
    · exact finish after exactEnd (lt_of_le_of_ne zero_le (Ne.symm zero))
        (NativeBodyPaths.interior_prefix (NativeCopiedBoundary.metric q start).1 before atX) (LowStation.begin_ q limit routing compare station j)

end UndirectedSSSP.NativeAssignedGraftBody
