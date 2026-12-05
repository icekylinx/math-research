import NativeAssignedGraftBody
/-! Correctness with independently prepared certified root itineraries.

 A hard receiver reached from any legal exterior writer gets the exact
direct physical distance and fires at that distance. This permits
arbitrary soft-to-hard and repeated-body returns, with independent old
donor and launch lanes on the actual calibrated physical forest. -/
noncomputable section
set_option maxHeartbeats 3300000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftInduction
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

open NativeAssignedGraftBody (Honest owners source_owner zero_end)
open NativeCopiedReceipts (Observed Local)
local notation "book" => (NativePreparedQuotedAgenda.run q P D (cfg) routing compare).book
local notation "R" => compiled L

structure Supplied (pick : Address N→Fin K) (v : Fin N) : Prop where
  hard : (G).owner.get v=none → Honest q limit routing compare pick v
  writes : v≠q.source → (G).owner.get v=none → ∃k,Observed R book ⟨⟨v,.hard⟩,k⟩ .direct (label q v)
  soft : ∀j,(G).owner.get v=some j → (∃k,Observed R book ⟨⟨v,.entry⟩,k⟩ .exterior (label q v)) ∨
    ∃u i,(G).owner.get u=some j ∧ Incident (OriginalRows.graph E) i u ((E).get i).weight v ∧ label q u+((E).get i).weight=label q v
  offers : ∀ req : outgoing v, Offers q limit routing compare pick v req

private theorem observed {p : NativeGroupedSolve.Parameters} {f : NativeMemoryJobs.Forest N}
    {config : NativePreparedQuotedLayout.Configuration q p f} {routes : NativePreparedQuotedRouting.Family q p f config}
    (order : DecidableLE ℝ) {a t : Handle q f} (event : Seen q p f config routes order a)
    {value : ℝ≥0} (write : DirectReceipts.Written (compiled (NativePreparedQuotedLayout.raw q p f config)) event.record t .direct value) :
    Observed (compiled (NativePreparedQuotedLayout.raw q p f config)) (NativePreparedQuotedAgenda.run q p f config routes order).book t .direct value :=
  ⟨event.record,event.logged.sample,write⟩

private theorem hard_receipt {pick : Address N→Fin K} (choose : Chosen q limit pick)
    {u v : Fin N} (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v)
    (tight : label q u+((E).get i).weight=label q v) (marked : ((T).get v).hard=true) (credit : Credit q limit routing compare pick u v i edge) :
    Honest q limit routing compare pick v ∧ ∃k,Observed R book ⟨⟨v,.hard⟩,k⟩ .direct (label q v) := by
  have honest : Honest q limit routing compare pick v := NativeAssignedGraftHardArrival.arrive q limit routing compare choose i edge tight marked credit.sender credit.eligible credit.funded
  have reg := (NativeRoles.exterior_hard_target T (P).guard i edge marked credit.eligible).1
  have outside : NativeBodyMemory.sameBody (G).owner.get u v=false := by
    apply Bool.eq_false_iff.mpr
    intro same
    obtain ⟨j,_,owned⟩ := (NativeBodyMemory.sameBody_eq ..).mp same
    exact Bool.noConfusion ((NativeMemoryShort.owner_soft q P v j owned).symm.trans marked)
  let b := actual q limit pick ⟨v,.hard⟩
  obtain ⟨row,keep,kind,dest,emit,_,_⟩ := NativeAssignedGraftExteriorRows.actual q limit routing compare choose i edge tight outside
    credit.sender ⟨.hard,.write .direct⟩ reg b rfl (NativeMemoryCopies.old_pack ..) (NativeAssignedGraftChoice.live q limit choose _)
  have write := emit.written (cache:=T) (factor:=(P).guard) keep (order:=.direct) (by rw [kind];rfl)
  rw [show row.op.id=i from congrArg NativeRoles.Operation.id kind,tight,dest] at write
  exact ⟨honest,b.slot,observed q compare credit.sender.seen write⟩

private theorem hard_offer {pick : Address N→Fin K} (choose : Chosen q limit pick) (v : Fin N) (marked : ((T).get v).hard=true)
    (honest : Honest q limit routing compare pick v) (req : outgoing v) : Offers q limit routing compare pick v req := by
  obtain ⟨ev,raw,due⟩ := honest
  let sender := direct q limit routing compare choose v .hard .hard rfl (NativeBaseHardPaths.hard_real marked) rfl
    (by intro h;exact (h rfl).elim) (fun _ => marked) ev raw
  exact ⟨⟨_,sender,NativeRoles.exterior_hard_source T (P).guard marked,.inl due.le⟩⟩

private theorem entrance {pick : Address N→Fin K} {v : Fin N} {j : Fin (G).bodyCount} (cross : Crossing G (label q) j v)
    (prior : Supplied q limit routing compare pick cross.tail) : Nonempty (Entrance q limit routing compare pick j cross.head) := by
  obtain ⟨req,equal,_⟩ := NativeDemandInduction.entry_req (label q) cross
  obtain ⟨credit⟩ := prior.offers req
  have owned : (G).owner.get req.head=some j := equal ▸ cross.inside
  have outside : NativeBodyMemory.sameBody (G).owner.get cross.tail req.head=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j',ox,oy⟩ := (NativeBodyMemory.sameBody_eq ..).mp yes
    exact cross.outside (ox.trans (oy.symm.trans owned))
  let first : Entrance q limit routing compare pick j req.head := ⟨cross.tail,req.id,req.edge,req.tight,outside,owned,credit⟩
  exact ⟨equal ▸ first⟩

private theorem soft_receipt {pick : Address N→Fin K} (choose : Chosen q limit pick) {v : Fin N} {j : Fin (G).bodyCount}
    (cross : Crossing G (label q) j v) (entry : Entrance q limit routing compare pick j cross.head) :
    (∃k,Observed R book ⟨⟨v,.entry⟩,k⟩ .exterior (label q v)) ∨
      ∃u i,(G).owner.get u=some j ∧ Incident (OriginalRows.graph E) i u ((E).get i).weight v ∧ label q u+((E).get i).weight=label q v := by
  have route := cross.suffix
  have tight := cross.length
  generalize ha : cross.head=a at route tight
  generalize hw : cross.rest=w at route tight
  cases route with
  | nil =>
    left
    have entered := Entrance.exit q limit routing compare entry choose
    have partial_ : ∃k,Observed R book ⟨⟨cross.head,.entry⟩,k⟩ .exterior (label q cross.head) := ⟨(actual q limit pick ⟨cross.head,.entry⟩).slot,entered⟩
    exact ha ▸ partial_
  | @snoc x y len z i prev edge owned =>
    obtain ⟨_,dist,weight⟩ := NativeAssignedGraftSuffix.prefixes q prev edge tight
    exact .inr ⟨x,i,owned.1,weight ▸ edge,weight ▸ dist⟩

theorem supplies {pick : Address N→Fin K} (choose : Chosen q limit pick) (first : pick ⟨q.source,.hard⟩=0) :
    ∀v,Supplied q limit routing compare pick v := by
  apply NativeShortestDependencies.demands G (label q)
  intro v prior
  cases owner : (G).owner.get v with
  | none =>
    have marked : ((T).get v).hard=true := by rw [NativeRoles.table_read];exact (owners q v).mp owner
    have step : Honest q limit routing compare pick v ∧ (v≠q.source → ∃k,Observed R book ⟨⟨v,.hard⟩,k⟩ .direct (label q v)) := by
      by_cases source : v=q.source
      · subst v
        obtain ⟨event,raw,key⟩ := NativeAssignedGraftLowClocks.source q limit routing compare first
        have zero := (NativeCopiedBoundary.potential q).source
        exact ⟨⟨event,zero ▸ raw,by rw [zero,NNReal.coe_zero];exact key⟩,fun bad => (bad rfl).elim⟩
      · let parent := NativeCopiedBoundary.parent q v source
        let req : outgoing parent.tail := ⟨v,parent.id,parent.edge,NativeRoles.boundary_of_hard_right T marked,parent.tight⟩
        have positive : 0<((E).get parent.id).weight := by simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q parent.id
        have earlier := NativeShortestDependencies.edge_height_lt G (label q) parent.edge positive parent.tight
        obtain ⟨credit⟩ := (prior parent.tail earlier).offers req
        obtain ⟨honest,written⟩ := hard_receipt q limit routing compare choose parent.id parent.edge parent.tight marked credit
        exact ⟨honest,fun _ => written⟩
    exact ⟨fun _ => step.1,fun away _ => step.2 away,fun j inside => (Option.some_ne_none j (inside.symm.trans owner)).elim,
      hard_offer q limit routing compare choose v marked step.1⟩
  | some j =>
    obtain ⟨cross⟩ := NativeShortestDependencies.last_crossing G (label q) (NativeCopiedBoundary.metric q)
      (NativeGroupedSolve.positive q) (source_owner q) owner
    obtain ⟨entry⟩ := entrance q limit routing compare cross (prior cross.tail cross.earlier)
    refine ⟨fun no => (Option.some_ne_none j (owner.symm.trans no)).elim,
      fun _ no => (Option.some_ne_none j (owner.symm.trans no)).elim,?_,?_⟩
    · intro k has
      obtain rfl := Option.some.inj (owner.symm.trans has)
      exact soft_receipt q limit routing compare choose cross entry
    · intro req
      exact NativeAssignedGraftBody.served q limit routing compare choose owner req cross entry
        (fun u hard small => (prior u small).hard hard)

theorem local_receipts : Local R book q.source (G).owner.get (label q) := by
  obtain ⟨pick,first,choose⟩ := NativeAssignedGraftChoice.common q limit
  let full := supplies q limit routing compare choose first
  exact ⟨NativeCopiedBoundary.potential q,fun v => (full v).writes,fun v => (full v).soft⟩

end UndirectedSSSP.NativeAssignedGraftInduction
