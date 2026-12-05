import NativeMountedMemoryCoverage
import NativeGraftLocations
import NativeMemoryLaunch
import NativeMemoryOperating

/-! Dispatch an ordinary mounted occurrence through both memory placements.
Its two fiber positions, original operation ordinal, donor memory and
launch lane survive registration in the actual doubled writer bank. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryDispatch
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeCopiedRows (Copy Registered)
open NativeOldRegistration (Demand base)
open NativeMarkedFiberJobs (live location)
open NativeMountedMemoryCoverage (Routed)
open OrderedCuts (Location)
set_option quotPrecheck false
set_option maxHeartbeats 850000

private theorem live_base {n count : Nat} {ts : Nat→MarkTree.Tree ℝ} (tags : NativeMarkedFiberJobs.Anchors n ts)
    (a : NativeRoles.Address n) (i : Fin (NativeMarkedFiberJobs.slots count tags)) :
    live count tags ⟨base a,i⟩=live count tags ⟨a,i⟩ := by simp only [live,NativeMarkedFiberJobs.size,NativeGraftLocations.base_base]

private theorem location_base {n count : Nat} {ts : Nat→MarkTree.Tree ℝ} (tags : NativeMarkedFiberJobs.Anchors n ts)
    (fallback : Location ts) (a : NativeRoles.Address n) (i : Fin (NativeMarkedFiberJobs.slots count tags)) :
    location count tags fallback ⟨base a,i⟩=location count tags fallback ⟨a,i⟩ := by
  simp only [location,NativeGraftLocations.base_base]

private theorem launch_ok {d e c : Nat} {edges : NativeRoles.Edges d e} (op : NativeRoles.Operation edges) (num : Nat) (i j : Fin c) :
    (⟨num,op,i,j,i⟩ : Registered edges c).launchFits=true := by
  cases how : op.dispatch <;> simp [Registered.launchFits,how]

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "K" => NativeMemoryJobs.capacity q D
local notation "par" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q par
local notation "T" => NativeRoles.table G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T (par).guard
local notation "M" => NativeBodyMemory.fromGeometry G
variable (start : Fin (NativeMemoryJobs.capacity q (NativeMountedCopyMemory.forest fees f eps)))
local notation "prior" => NativeMemoryRegistration.prior q par D ε start
local notation "addr" => location (D).count (D).names (D).fallback

noncomputable def original {ord : Nat} {op : NativeRoles.Operation E} (r : Routed fees f eps (.original ord op)) : Registered E K :=
  ⟨ord,op,r.left,r.right,r.left⟩

theorem registered {ord : Nat} {op : NativeRoles.Operation E} (generated : (op,ord)∈(ops).zipIdx)
    (r : Routed fees f eps (.original ord op)) :
    original fees f eps r∈NativeCopiedRows.register ops (prior).placement (prior).permits := by
  apply (NativeCopiedRows.register_exact ..).mpr
  refine ⟨generated,(live_base (D).names op.tail r.left).symm.trans r.warm,(live_base (D).names op.head r.right).symm.trans r.resident,
    launch_ok op ord _ _,?_⟩
  rw [NativeRegularOrderedPayments.permits_exact]
  change NativeOldRegistration.test (NativeDelays.operation ε (par).guard T op).barrier
    (addr ⟨op.tail,r.left⟩) (addr ⟨op.head,r.right⟩)=true
  rw [←location_base (D).names (D).fallback op.tail r.left,←location_base (D).names (D).fallback op.head r.right]
  exact r.paid

variable (η : ℝ)
local notation "raw" => NativeMemoryRegistration.raw q par D ε η start

theorem variant {ord : Nat} {op : NativeRoles.Operation E} (generated : (op,ord)∈(ops).zipIdx)
    (r : Routed fees f eps (.original ord op)) (v : NativeBodyMemory.Variant op)
    (gen : v∈NativeBodyMemory.operationVariants G M op) (launch : Fin 2) :
    ∃a b : Fin 2,let o := NativeMemoryCopies.row (original fees f eps r) a b (NativeMemoryLaunch.lane op.dispatch a launch)
      o∈NativeCopiedRows.register ops (raw).placement (raw).permits ∧
      (NativeMemoryCopies.tracks op.tail.role=true → NativeMemoryCopies.read M o.tail=some v.band.tail) ∧
      (NativeMemoryCopies.tracks op.head.role=true → NativeMemoryCopies.read M o.head=some v.band.head) ∧
      (NativeMemoryCopies.tracks op.tail.role=false → a=0) ∧ (NativeMemoryCopies.tracks op.head.role=false → b=0) :=
  NativeMemoryLaunch.installed q par D ε η start _ (registered fees f eps start generated r) v gen launch

theorem host (w : NativeRoles.Wake N) (made : w∈NativeRoles.wakes T) (r : Routed fees f eps (.host w)) :
    let x := NativeMemoryCopies.lift (⟨⟨w.host,.hard⟩,r.left⟩ : Copy N K) 0
    let y := NativeMemoryCopies.lift (⟨⟨w.guest,.late⟩,r.right⟩ : Copy N K) 0
    ⟨x,.direct x.index.val,[.hostWake (NativeCopiedRows.fire T (raw).placement y) w.beta]⟩∈(NativeCopiedReceipts.compiled raw).batches ∧
      NativeOldRegistration.test ((ε:ℝ)*w.beta) (NativeMemoryJobs.clock q par D ε η (NativeMemoryRegistration.micro q) x)
        (NativeMemoryJobs.clock q par D ε η (NativeMemoryRegistration.micro q) y)=true := by
  let scope := NativeMemoryJobs.scope q par D ε η
  let x : Copy N K := ⟨⟨w.host,.hard⟩,r.left⟩
  let y : Copy N K := ⟨⟨w.guest,.late⟩,r.right⟩
  have atX := (NativeMemoryCopies.native_live G (prior).placement scope x r.warm).1
  have atY := (NativeMemoryCopies.native_live G (prior).placement scope y r.resident).1
  exact ⟨NativeCopiedRows.compiled_wake T (par).guard (raw).placement (raw).permits made _ _ atX atY,
    NativeMemoryOperating.hook q par D ε η ε.coe_nonneg (fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape) w made _ _ r.warm r.resident r.paid⟩

end UndirectedSSSP.NativeMountedMemoryDispatch
