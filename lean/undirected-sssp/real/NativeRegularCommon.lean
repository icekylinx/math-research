import NativeRegularFiberExecution
import NativeWideFiberExecution

/-! The bounded protected words on the paper's wide quotient choose
actual moved callbacks simultaneously. Original physical rows and
genuine low-site host wakes both retain their original predicates and
pay their working delay in this same source-seeded execution. -/

noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeRegularCommon
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeOldRegistration (Rows base InstalledAt Demand test)
open NativeOldFibers (Marks fiber)
open NativeFiberRelocation (extra extra' physical old relocate exact_slot)
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeRoles (Address)
open MarkTree (Site)
open OrderedCuts (Location Hierarchy)
open CompleteNativeGrid (PositiveWidths)

variable {n m count : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient)
variable (upper : Nat → ClockTree) (inner : (r : Nat) → Site (upper r) → ClockTree)
  (cap : (r : Nat) → Site (upper r) → ℝ)
  (tags : Marks q.addresses.size (NativeCappedForest.family upper inner cap))
  (fallback : Location (NativeCappedForest.family upper inner cap)) (ε ceiling : ℝ)
  (ep : 0<ε) (cp : 0<ceiling) (widths : ∀ i : Fin count, PositiveWidths (NativeCappedForest.family upper inner cap i.val))
local notation "P" => parameters q.addresses.size
local notation "G" => geometry q P
local notation "K" => extra' G ε (P).guard tags ceiling count+1
local notation "O" => old tags count fallback
local notation "F" => physical G ε (P).guard tags ceiling count fallback
local notation "data" => NativeRoles.table G

variable (scope : Copy q.addresses.size (extra' (geometry q (parameters q.addresses.size)) ε (parameters q.addresses.size).guard tags ceiling count+1) → Nat)
  (bottom : Copy q.addresses.size (extra' (geometry q (parameters q.addresses.size)) ε (parameters q.addresses.size).guard tags ceiling count+1) → ℝ)

private theorem guard (n : Nat) : 1≤(parameters n).guard := by norm_num [parameters]

local notation "A" => NativeFiberRelocation.anchors G ε (P).guard tags ceiling
local notation "D" => NativeFiberRelocation.fallback' G ε (P).guard tags ceiling fallback
local notation "start" => NativeFiberExecution.startSlot q P tags fallback ε ceiling count

include ep cp widths in
private theorem preWidths (i : Fin count) : PositiveWidths (NativeFiberGatePrices.forest G ε (P).guard tags ceiling i.val) :=
  NativeFiberRefinement.physical_positive _ _ (widths i) (fun _ =>
    NativeFiberGatePrices.positive G ε (P).guard ceiling cp (NativeGroupedSolve.positive q) ep (guard _) _)

local notation "W" => preWidths q upper inner cap tags ε ceiling ep cp widths
local notation "X" => NativeRegularFiberExecution.family data ε A count D scope bottom W
abbrev program := NativeRegularFiberExecution.program q P A count D scope bottom W ε start
local notation "L" => program q upper inner cap tags fallback ε ceiling ep cp widths scope bottom
local notation "Chosen" => NativeFiberSelectedPaths.active q P

def work (e : NativeDemandWords.Request q.numerical) : ℝ :=
  match e with
  | .original _ op => (NativeDelays.operation ε (P).guard data op).work
  | .host w => ε*w.beta

/-- The only global solver-side inputs are the numbered local mesh
placement and its occupied names. Each protected request produces its
actual old-registered business row and its physical working-price test. -/
theorem common (C : ℝ≥0) (place : NativeWideFiberExecution.Position (count := count) q upper inner cap tags fallback ε C)
    (localShape : ∀ r x, Hierarchy (inner r x))
    (names : NativeWideFiberExecution.Names q upper inner cap tags (count := count)) :
    ∃ choose : Address q.addresses.size → Fin K, choose ⟨q.source,.hard⟩=(L).sourceSlot ∧
      ∀ e, Chosen e → Nonempty (NativeFiberSelectedPaths.path q P O ε e.tail) →
        InstalledAt (X).fibers (L).placement ε (P).guard data choose e ∧
        test (work q ε e) (NativeFiberJobs.point X ⟨e.fromRole,choose e.tail⟩)
          (NativeFiberJobs.point X ⟨e.toRole,choose e.head⟩)=true := by
  let src : Address q.addresses.size := ⟨q.source,.hard⟩
  obtain ⟨oldPick,initial,bounded,selected⟩ := NativeOldRegistration.common_installed O
    (NativeCappedForest.shape upper inner cap localShape) (fun _ => 0) ε (P).guard data Chosen
    (fun _ active => active.1) src (fun word => NativeWideWordLifts.bounded q upper inner cap O C ε
      (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q) Chosen (fun _ active => active) place localShape word)
  let choose := fun a => relocate G ε (P).guard tags ceiling count fallback a (oldPick a)
  refine ⟨choose,congrArg (relocate G ε (P).guard tags ceiling count fallback src) (Fin.ext initial),?_⟩
  intro e active reached
  have room (v : Address q.addresses.size) (named : 0<(fiber count tags v).size) : (oldPick v).val<(fiber count tags v).size := by
    have upperB := bounded v
    change (oldPick v).val≤(fiber count tags v).size-1 at upperB
    omega
  have named : 0<(fiber count tags e.tail).size ∧ 0<(fiber count tags e.head).size := by
    cases e with
    | original k op => exact ⟨names op.tail,names op.head⟩
    | host wake => exact ⟨names ⟨wake.host,.hard⟩,names ⟨wake.guest,.late⟩⟩
  have tested := (selected e active reached).1
  obtain ⟨tailOn,i,tailName,tailAt⟩ := exact_slot G ε (P).guard tags ceiling count fallback e.tail (oldPick e.tail) (room _ named.1)
  obtain ⟨headOn,j,headName,headAt⟩ := exact_slot G ε (P).guard tags ceiling count fallback e.head (oldPick e.head) (room _ named.2)
  have saved : test (e.fee ε (P).guard data) ((F).location e.tail (choose e.tail)) ((F).location e.head (choose e.head))=true := by
    dsimp only [choose]
    rw [tailAt,headAt]
    exact NativeFiberGatePrices.transport G ε (P).guard tags ceiling active.1 _ _ _ _ i j tailName tested
  have sourceLive : (L).placement.live ⟨e.fromRole,choose e.tail⟩=true := by cases e <;> exact decide_eq_true tailOn
  have headLive : (L).placement.live ⟨e.toRole,choose e.head⟩=true := by cases e <;> exact decide_eq_true headOn
  have issued := NativeOldRegistration.installed_at (X).fibers (L).placement ε (P).guard data choose e active.1 sourceLive headLive
    ((NativeExtremeAnchors.test_exact (NativeRegularFiberExecution.frames data ε A) _ _ _).trans saved)
  refine ⟨issued,?_⟩
  have originalShape (i : Nat) : Hierarchy (NativeFiberGatePrices.forest G ε (P).guard tags ceiling i) :=
    NativeFiberRefinement.physical_ordered _ _
  cases e with
  | original id op =>
    exact NativeRegularFiberExecution.operation q P A count D scope bottom W ε start originalShape ep.le (guard _)
      ⟨id,op,choose (base op.tail),choose (base op.head),choose (base op.tail)⟩ issued
  | host wake =>
    exact NativeRegularFiberExecution.hook q P A count D scope bottom W ε originalShape ep.le wake active.1
      (choose ⟨wake.host,.hard⟩) (choose ⟨wake.guest,.late⟩) sourceLive headLive saved

/-- The selected source slot is allocated and observed at zero before
any correctness argument chooses its protected path. -/
theorem source (compare : DecidableLE ℝ)
    (named : 0<(fiber count tags ⟨q.source,.hard⟩).size) :
    ∃ x : NativeCopiedAdmission.Seen L (L).source, x.record.2.direct (L).source=some 0 := by
  let origin : Address q.addresses.size := ⟨q.source,.hard⟩
  have mounted := (exact_slot G ε (P).guard tags ceiling count fallback origin 0 named).1
  have sourceLive : NativeMarkedFiberJobs.live count A (L).source=true := decide_eq_true mounted
  have marked : ((data).get q.source).hard=true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q P) (NativeGroupedSolve.positive q) (P).blockPositive (P).half
      (P).halfPositive (P).candidate (P).comparable (P).guard
  have present : NativeBaseJobs.real data (L).source.role=true := by
    change NativeBaseJobs.real data origin=true
    simp [origin,NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,marked]
  have covered := NativeRegularFiberExecution.covers q P A count D scope bottom W ε start (L).source sourceLive present
  have enabled : GraphForest.rootEnabled (L).seeds (NativeCopiedAdmission.native L).book ((L).placement.root (L).source)=true :=
    (GraphActivation.enabled_iff ..).mpr (.inl (List.mem_singleton_self _))
  obtain ⟨x⟩ := NativeCopiedAdmission.seen L (NativeFiberJobs.ordered ..) (L).source covered enabled
  exact ⟨x,(NativeCopiedReceipts.source_read compare L).2 _ (x.sampled compare)⟩

end UndirectedSSSP.NativeRegularCommon
