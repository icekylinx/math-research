import NativeAssignedGraftFirstHop
import NativeAssignedGraftLowExit
import NativeAssignedGraftTerminalLeg
/-! Correctness with independently prepared certified root itineraries.

 Physical service of a backward-selected sentinel. The active bound
is evaluated with its actual memory, while the independently selected
passive ticket is ready in the serving callback's real pre-bank. -/
noncomputable section
set_option maxHeartbeats 4200000
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativeAssignedGraftHighExit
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
open NativeGraftBackwardsLanes (preceding native_dest)
open NativeAssignedGraftLaneWrites (placed)
open NativeRoles (Role)
open NativeCopiedRows (Copy)

def Starts (pick : Address N→Fin K) (j : Fin (G).bodyCount) (u : Fin N) :=
  ∀ (a : Handle q D) (band : Band ℝ), Named q (.mounted limit) pick u a band →
    Served q limit routing compare pick j a (price q u band) ∨
      ∃event : O a, event.record.2.direct a=some (label q u) ∧ event.record.1.key≤price q u band

theorem actual {pick : Address N→Fin K} (choose : Chosen q limit pick) (j : Fin (G).bodyCount) {u v : Fin N}
    (i : Fin q.packed.size) (edge : Incident (OriginalRows.graph E) i u ((E).get i).weight v)
    (tight : label q u+((E).get i).weight=label q v) (ox : (G).owner.get u=some j) (oy : (G).owner.get v=some j)
    (starts : Starts q limit routing compare pick j u) (role : Role) (mode : role=.early ∨ role=.late) :
    let b := NativeAssignedGraftChoice.actual q limit pick ⟨v,role⟩
    ∃term : O b,term.record.1.key≤(label q v:ℝ)+(NativeRoles.phase T ⟨v,role⟩).offset := by
  intro b
  obtain ⟨past,nativeY,lo,jv⟩ := native_dest q (.mounted limit) (NativeAssignedGraftChoice.legacy q limit choose) v j oy
  obtain ⟨next,nativeX,a,named⟩ := preceding q (.mounted limit) (NativeAssignedGraftChoice.legacy q limit choose) u v ((E).get i).weight j ox oy _ past jv
  let w := ((E).get i).weight
  let back := advance past next (long q u v w)
  let cap := (label q v:ℝ)+(NativeRoles.phase T ⟨v,role⟩).offset
  have real := NativeGraftSoftTargets.real (.inr mode)
  let op := NativeRoles.attach E i u v edge ⟨.receipt,.ready⟩ ⟨role,.scalar real⟩
  let fixed := NativeRoles.attach E i u v edge ⟨.sentinel,.direct ⟨u,.sentinel⟩⟩ ⟨role,.scalar real⟩
  have softX := NativeMemoryShort.owner_soft q P u j ox
  have softY := NativeMemoryShort.owner_soft q P v j oy
  have available : (⟨role,.scalar real⟩ : NativeRoles.Target)∈NativeGraftInteriorOperations.targets := by
    rcases mode with rfl|rfl <;> simp [NativeGraftInteriorOperations.targets]
  have register (src : NativeRoles.Source N) (allow : src∈NativeGraftInteriorOperations.sources u) :=
    NativeGraftInteriorOperations.registered T (P).guard i edge j softX softY
      (by simpa only [NativeRoles.table_read] using ox) (by simpa only [NativeRoles.table_read] using oy)
      src allow ⟨role,.scalar real⟩ available
  obtain ⟨id,num⟩ := NativeBaseHardPaths.numbered (register ⟨.receipt,.ready⟩ (by simp [NativeGraftInteriorOperations.sources]))
  let F := NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
  have reach := NativeFiberSelectedPaths.real q P F delta ⟨u,.sentinel⟩
    (by simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,softX])
  have sx : a.site=u := congrArg Address.site named.1
  have start : ∃(c : Handle q D) (now : O c) (t : Handle q D),c∈roster q P D ∧ (G).owner.get c.site=some j ∧
      c.role.role=.sentinel ∧ (clock c).tree=(clock a).tree ∧ scope c=scope a ∧ now.record.1.key≤price q u back ∧
      t.role=⟨u,.receipt⟩ ∧ old t.slot=pick ⟨u,.sentinel⟩ ∧ (L).placement.live t=true ∧
      (now.record.2.bank.done t=some (label q u) ∨ (c=a ∧ now.record.2.direct a=some (label q u))) := by
    rcases starts a back named with prior|⟨event,raw,due⟩
    · obtain ⟨c,now,t,l,o,f,h,g,due_,ok,listed,raw⟩ := prior
      rw [sx] at ok raw
      exact ⟨c,now,t,l,o,f,h,g,due_,ok.role,ok.slot,((NativeMemoryJobs.roster_exact q P D _).mp listed).2,.inl raw⟩
    · exact ⟨a,event,NativeAssignedGraftChoice.actual q limit pick ⟨u,.receipt⟩,named.2.2.1,sx ▸ ox,congrArg Address.role named.1,
        rfl,rfl,due,rfl,NativeMemoryCopies.old_pack ..,NativeAssignedGraftChoice.live q limit choose _,.inr ⟨rfl,raw⟩⟩
  obtain ⟨c,now,t,listed,oc,first,home,shared,due,token,oldT,liveT,reads⟩ := start
  let r : currentRow q D := ⟨id,op,t.slot,b.slot,a.slot⟩
  have isTail : r.tail=t := by cases t with | mk ad k => exact congrArg (fun name => Copy.mk name k) token.symm
  have isProxy : proxy r=a := by cases a with | mk ad k => exact congrArg (fun name => Copy.mk name k) named.1.symm
  have liveB := NativeAssignedGraftChoice.live q limit choose (⟨v,role⟩ : Address N)
  have stored := placed q limit choose id op ⟨num,tight⟩ reach t a b token rfl oldT (NativeMemoryCopies.old_pack ..) liveT liveB rfl
  have here := NativeAssignedGraftHighHop.fits q (cfg) (r:=r)
    isProxy first home (by rw [sx,oc,ox]) shared
  have pos : 0<w := by simpa only [w,HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i
  have diff : u≠v := by intro eq;rw [eq] at tight;change label q v+w=label q v at tight;exact (lt_add_of_pos_right _ pos).ne tight.symm
  let B := fun k : Fin N => if k=u then back.bottom else past.bottom
  have bx : B u=back.bottom := ite_eq_left rfl
  have by_ : B v=past.bottom := ite_eq_right diff.symm
  have target := NativeAssignedGraftChoice.native_read q limit choose (⟨v,role⟩ : Address N)
  change read M b=some (native M v) at target;rw [nativeY] at target
  have slots : old r.launchSlot=old r.fromSlot := named.2.1.trans oldT.symm
  obtain ⟨fee,nn,pay,bill⟩ := NativeAssignedGraftTerminalLeg.classify q limit
    r stored c rfl mode slots listed (isProxy ▸ named.2.2.1) here j oc ox oy past next nativeX target B by_ bx
    (isProxy ▸ named.2.2.2)
  have atU : NativeActivePayments.limit G (label q) B u=price q u back := by unfold NativeActivePayments.limit;rw [bx];rfl
  have atV : NativeActivePayments.limit G (label q) B v=NativeSoftBudgets.sentinelLimit G (label q) v := by
    unfold NativeActivePayments.limit PhysicalPrices.active
    rw [by_,PhysicalPrices.native_debt (show past.bottom≤NativePassivePayments.r G v from lo),add_zero]
    change (label q v:ℝ)+NativeBodyMemory.radius G v-((T).get v).envelope.b.eval=
      (label q v:ℝ)+(((T).get v).radius-((T).get v).envelope.b.eval)
    have rad : (((T).get v).radius:ℝ)=NativeBodyMemory.radius G v := by rw [NativeRoles.table_read];rfl
    rw [rad];ring
  have funding := NativeActivePayments.step_paid edge tight
    (show NativeBodyPaths.BodySite G j u from ⟨softX,by simpa only [NativeRoles.table_read] using ox⟩)
    (show NativeBodyPaths.BodySite G j v from ⟨softY,by simpa only [NativeRoles.table_read] using oy⟩) B bill
  rw [atU,atV] at funding
  have paid : now.record.1.key+fee≤cap := ((add_le_add_left due fee).trans funding).trans (NativeAssignedGraftLowExit.phase q v j oy role (.inr mode))
  have apart : c≠b := by
    intro eq
    have bad : NativeRoles.Role.sentinel=role := first.symm.trans (congrArg (fun h : Handle q D => h.role.role) eq)
    rcases mode with rfl|rfl <;> cases bad
  have dist : (label q u:ℝ)+((E).get i).weight=(label q v:ℝ) := by exact_mod_cast tight
  have quote : NativeCopiedProxyTimes.charge q P r (label q u)≤cap := (congrArg (·+(NativeRoles.phase T ⟨v,role⟩).offset) dist).le
  rcases reads with raw|⟨eq,raw⟩
  · exact NativePreparedQuotedWriters.ready q P D (cfg) routing compare now r stored rfl
      (isProxy ▸ ((NativeMemoryJobs.roster_exact q P D a).mp named.2.2.1).2) here _ (isTail ▸ raw) rfl apart fee nn pay cap quote paid
  · obtain ⟨idx,idxOK⟩ := NativeBaseHardPaths.numbered (register ⟨.sentinel,.direct ⟨u,.sentinel⟩⟩ (by simp [NativeGraftInteriorOperations.sources]))
    have onA := ((NativeMemoryJobs.roster_exact q P D a).mp named.2.2.1).2
    have cb : NativeAssignedGraftEmitter.Reads q limit fixed c now.record a (label q u) := .inl
      ⟨congrArg NativeRoles.Dispatch.direct ((congrArg Copy.role eq).trans named.1).symm,eq.symm,raw⟩
    obtain ⟨st,keep,kind,_,head,emit⟩ := NativeAssignedGraftLaneWrites.actual q limit choose idx fixed ⟨idxOK,tight⟩ reach a c b
      now.record now.address.symm named.1 rfl named.2.1 (NativeMemoryCopies.old_pack ..) onA (eq ▸ onA) liveB _ cb
    have effect : ∃h,st.op.effect=.scalar h := by rw [kind];exact ⟨_,rfl⟩
    obtain ⟨_,effect⟩ := effect
    have headQuote : NativeCopiedProxyTimes.charge q P st (label q u)≤cap := by rw [NativeCopiedProxyTimes.charge,kind];exact quote
    obtain ⟨event,upper⟩ := NativePreparedQuotedWriters.actual q P D (cfg) routing compare now st keep _ emit effect
      (head ▸ apart) fee nn (head ▸ pay) cap headQuote paid
    exact head ▸ ⟨event,upper⟩

end UndirectedSSSP.NativeAssignedGraftHighExit
