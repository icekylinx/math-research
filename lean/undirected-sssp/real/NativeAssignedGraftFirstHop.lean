import NativeAssignedGraftDirectStep
import NativeAssignedGraftLaneWrites
import NativeAssignedGraftHighHop
import NativeGraftBackwardsLanes
/-! Correctness with independently prepared certified root itineraries.

 Physical service of a backward-selected sentinel. The active bound
is evaluated with its actual memory, while the independently selected
passive ticket is ready in the serving callback's real pre-bank. -/
noncomputable section
set_option maxHeartbeats 4200000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftFirstHop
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
theorem actual {pick : Address N→Fin K} (choose : Chosen q limit pick) {start : Fin N} (root : Received q limit routing compare pick start)
    (j : Fin (G).bodyCount) {u v : Fin N} (i : Fin q.packed.size)
    (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v) (tight : label q u+((E).get i).weight=label q v)
    (ox : (G).owner.get u=some j) (oy : (G).owner.get v=some j) (high : (NativeSoftBudgets.classifier G (label q)).low v=false)
    (walk : Protected (Seed start) (Leg G j) ⟨v,.receipt⟩)
    (a b : Handle q D) (past next : Band ℝ) (nativeX : native M u=some next)
    (atB : Named q (.mounted limit) pick v b past)
    (atA : Named q (.mounted limit) pick u a (advance past next (long q u v ((E).get i).weight)))
    (now : O a) (readDirect : now.record.2.direct a=some (label q u))
    (due : now.record.1.key≤price q u (advance past next (long q u v ((E).get i).weight))) :
    Served q limit routing compare pick j b (price q v past) := by
  let w := ((E).get i).weight
  let op := NativeRoles.attach E i u v edge ⟨.receipt,.ready⟩ ⟨.sentinel,.scalar rfl⟩
  have hardX := NativeMemoryShort.owner_soft q P u j ox
  have hardY := NativeMemoryShort.owner_soft q P v j oy
  have gen : op∈ops := NativeGraftInteriorOperations.registered T (P).guard i edge j hardX hardY
    (by simpa only [NativeRoles.table_read] using ox) (by simpa only [NativeRoles.table_read] using oy)
    _ (by simp [NativeGraftInteriorOperations.sources]) _ (by simp [NativeGraftInteriorOperations.targets])
  obtain ⟨id,number⟩ := NativeBaseHardPaths.numbered gen
  let t := NativeAssignedGraftChoice.actual q limit pick ⟨u,.receipt⟩
  have sx : a.site=u := congrArg Address.site atA.1
  have sy : b.site=v := congrArg Address.site atB.1
  let F := NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
  have real : NativeBaseJobs.real T ⟨u,.sentinel⟩=true := by simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,hardX]
  have reachable := NativeFiberSelectedPaths.real q P F delta ⟨u,.sentinel⟩ real
  have witness : Witness q (.mounted limit) pick ⟨u,.receipt⟩ t :=
    ⟨rfl,NativeMemoryCopies.old_pack ..,⟨_,NativeAssignedGraftChoice.native_read q limit choose _⟩,reachable⟩
  obtain ⟨r,oldStored,kind,tail,dest,la,launcher,back⟩ := NativeGraftReadyRows.installed q (.mounted limit) (NativeAssignedGraftChoice.legacy q limit choose) id op ⟨number,tight⟩ t b
    witness (NativeAssignedGraftChoice.live q limit choose _) atB.1 atB.2.1 rfl rfl rfl j ox oy (some past) atB.2.2.2
  have storedRow := (NativeAssignedGraftEmitter.registered q limit r).mpr oldStored
  have xSite : r.tail.site=u := congrArg NativeRoles.Address.site (congrArg NativeRoles.Operation.tail kind)
  have ySite : r.head.site=v := congrArg NativeRoles.Address.site (congrArg NativeRoles.Operation.head kind)
  have idEq : r.op.id=i := congrArg NativeRoles.Operation.id kind
  have rad := NativeGraftBackwardsLanes.long_eq q op
  change NativeBodyMemory.longEdge G op=long q u v w at rad
  change read M (proxy r)=some (NativeBodyMemory.move M true (NativeBodyMemory.longEdge G op) u (some past)) at back
  simp only [NativeBodyMemory.move,nativeX,ite_true,rad] at back
  have sameProxy : proxy r=a := NativeGraftPassivePaths.lane_unique q (.mounted limit) (proxy r) a
    ((congrArg (fun y : Fin N => (⟨y,.sentinel⟩ : Address N)) xSite).trans atA.1.symm)
    (la.trans atA.2.1.symm) back atA.2.2.2
  have here : Scope T (L).placement a r := by
    rw [←sameProxy]; exact ⟨rfl,rfl,rfl,rfl⟩
  let direct := NativeRoles.attach E i u v edge ⟨.sentinel,.direct ⟨u,.sentinel⟩⟩ ⟨.sentinel,.scalar rfl⟩
  have reg : direct∈ops := NativeGraftInteriorOperations.registered T (P).guard i edge j hardX hardY
    (by simpa only [NativeRoles.table_read] using ox) (by simpa only [NativeRoles.table_read] using oy)
    _ (by simp [NativeGraftInteriorOperations.sources]) _ (by simp [NativeGraftInteriorOperations.targets])
  obtain ⟨idx,num⟩ := NativeBaseHardPaths.numbered reg
  have onA := ((NativeMemoryJobs.roster_exact q P D _).mp atA.2.2.1).2
  have onB := ((NativeMemoryJobs.roster_exact q P D _).mp atB.2.2.1).2
  obtain ⟨st,issued,kindSt,_,toSt,emits⟩ := NativeAssignedGraftLaneWrites.actual q limit choose idx direct ⟨num,tight⟩ reachable
    a a b now.record now.address.symm atA.1 atB.1 atA.2.1 atB.2.1 onA onA onB (label q u)
    (.inl ⟨congrArg NativeRoles.Dispatch.direct atA.1.symm,rfl,readDirect⟩)
  have pos : 0<w := by simpa only [w,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  have diff : u≠v := by intro eq;rw [eq] at tight;change label q v+w=label q v at tight;exact (lt_add_of_pos_right _ pos).ne tight.symm
  let B := fun k : Fin N => if k=u then (advance past next (long q u v w)).bottom else past.bottom
  have bx : B u=(advance past next (long q u v w)).bottom := ite_eq_left rfl
  have by_ : B v=past.bottom := ite_eq_right diff.symm
  have xl : B r.tail.site=(advance past next (decide (4*max (radius G r.tail.site:ℝ) (radius G r.head.site)<((E).get r.op.id).weight))).bottom := by rw [xSite,ySite,idEq];exact bx
  have actualBand : read M (proxy r)=some (some (advance past next (decide (4*max (radius G r.tail.site:ℝ) (radius G r.head.site)<((E).get r.op.id).weight)))) := by
    rw [xSite,ySite,idEq];exact back
  have sourcePrice : NativeActivePayments.limit G (label q) B r.tail.site=price q u (advance past next (long q u v w)) := by
    rw [xSite];unfold NativeActivePayments.limit;rw [bx];rfl
  have destPrice : NativeActivePayments.limit G (label q) B r.head.site=price q v past := by
    rw [ySite];unfold NativeActivePayments.limit;rw [by_];rfl
  have slots : old r.launchSlot=old r.fromSlot := by
    change old r.launchSlot=old r.tail.slot
    rw [tail];exact la.trans witness.slot.symm
  have out := NativeAssignedGraftDirectStep.actual q limit routing compare choose root j r storedRow
    (by change r.op.tail.role=_;rw [kind];rfl) (by change r.op.head.role=_;rw [kind];rfl) slots
    (by rw [dest,sy];exact atB.2.1) launcher a now atA.2.2.1 (sx ▸ ox) here st issued (toSt.trans dest.symm)
    ((congrArg NativeRoles.Operation.id kindSt).trans idEq.symm) (xSite ▸ emits)
    (xSite ▸ ox) (ySite ▸ oy) (by rw [xSite,ySite,idEq];exact tight)
    (ySite ▸ high) (ySite ▸ walk) past next (xSite ▸ nativeX) (dest ▸ atB.2.2.2) B (ySite ▸ by_) xl actualBand
    (by rw [kindSt];exact ⟨rfl,rfl⟩) (due.trans_eq sourcePrice.symm)
  rwa [destPrice,dest] at out

end UndirectedSSSP.NativeAssignedGraftFirstHop
