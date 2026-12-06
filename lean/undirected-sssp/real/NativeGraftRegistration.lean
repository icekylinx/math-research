import NativeGraftWords
import NativeMemoryOperating
import NativeMemoryLaunch

/-! Common protected copies in the actual two-lane memory executor.
Every selected numbered scalar or ticket variant retains its endpoint
memory and its physical working bound. A selected host wake is issued
at its actual paid hard and late callbacks. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftRegistration
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address)
open NativeCopiedRows (Copy Registered)
open NativeMemoryRegistration (raw prior micro)
open NativeMemoryJobs (capacity)
open NativeOldRegistration (base test)
open NativeGraftWords (forest)
open NativeFiberSelectedPaths (active path)
open NativeMemoryCopies (tracks read lift row)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest) (δ : ℝ≥0) (pos : 0<δ) (ε : ℝ)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => forest q limit δ pos
local notation "K" => capacity q D
local notation "old" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "start" => (0 : Fin K)
local notation "src" => (⟨q.source,.hard⟩ : Address N)
local notation "L" => raw q P D δ ε start
local notation "ops" => NativeRoles.operations E T (P).guard
local notation "clock" => NativeMemoryJobs.clock q P D δ ε (micro q)

def variant (pick : Address N→Fin K) (id : Nat) (op : NativeRoles.Operation E) : Prop :=
  ∀v∈NativeBodyMemory.operationVariants G M op, ∀ launch : Fin 2,
    let oldRow : Registered E K := ⟨id,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
    ∃ i j k : Fin 2, let r := row oldRow i j k
      r∈NativeCopiedRows.register ops (L).placement (L).permits ∧
      (tracks op.tail.role=true → read M r.tail=some v.band.tail) ∧
      (tracks op.head.role=true → read M r.head=some v.band.head) ∧
      (tracks op.tail.role=false → i=0) ∧ (tracks op.head.role=false → j=0) ∧
      (op.dispatch=.ready → k=launch) ∧
      (∀dest,op.dispatch=.terminal dest → k=launch) ∧
      test (max (NativeDelays.operation δ (P).guard T op).work
        (max (2*ε*NativeBodyMemory.radius G r.tail.site) (2*ε*NativeBodyMemory.radius G r.head.site))) (clock r.tail) (clock r.head)=true ∧
      (NativeMemoryTargets.direction r.tail.role.role=none → NativeMemoryTargets.direction r.head.role.role=some false →
        test (NativeDelays.operation δ (P).guard T op).work (clock r.tail) (clock r.head)=true)

def hook (pick : Address N→Fin K) (w : NativeRoles.Wake N) : Prop :=
  let a : Copy N K := ⟨⟨w.host,.hard⟩,pick ⟨w.host,.hard⟩⟩
  let z : Copy N K := ⟨⟨w.guest,.late⟩,pick ⟨w.guest,.late⟩⟩
  let x := lift a 0
  let y := lift z 0
  ⟨x,.direct x.index.val,[.hostWake (NativeCopiedRows.fire T (L).placement y) w.beta]⟩∈
    (NativeCopiedRows.compiled (edges:=E) T (P).guard (L).placement (L).permits).batches ∧
    test ((δ:ℝ)*w.beta) (clock x) (clock y)=true

theorem with_slots (ep : 0≤ε) :
    ∃pick : Address N→Fin K,pick src=start ∧ (∀v,pick v≤(old).last v) ∧ ∀e,active q P e → Nonempty (path q P old δ e.tail) →
      match e with
      | .original id op => variant q limit δ pos ε pick id op
      | .host w => hook q limit δ pos ε pick w := by
  obtain ⟨pick,initial,below,common⟩ := NativeGraftWords.common q limit δ pos
  refine ⟨pick,initial,below,?_⟩
  intro e selected reached
  obtain ⟨paid,issued⟩ := common e selected reached
  have guard : 1≤(P).guard := by norm_num [NativeRadialCompiler.parameters]
  let older := prior q P D δ start
  let scope := NativeMemoryJobs.scope q P D δ ε
  cases e with
  | original ord op =>
    let r : Registered E K := ⟨ord,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
    intro v gen launch
    obtain ⟨i,j,kept,tail,head,first,second⟩ := NativeMemoryLaunch.installed q P D δ ε start r issued v gen launch
    refine ⟨i,j,NativeMemoryLaunch.lane op.dispatch i launch,kept,tail,head,first,second,fun how => ?_,fun dest how => ?_,?_,?_⟩
    · rw [how];rfl
    · rw [how];rfl
    · exact NativeMemoryOperating.edge q P D δ ε δ.coe_nonneg ep guard (NativeGraftWords.all_shapes q limit δ pos) start _ kept
    · exact NativeMemoryOperating.frozen_edge q P D δ ε δ.coe_nonneg guard (NativeGraftWords.all_shapes q limit δ pos) start _ kept
  | host w =>
    let a : Copy N K := ⟨⟨w.host,.hard⟩,pick ⟨w.host,.hard⟩⟩
    let z : Copy N K := ⟨⟨w.guest,.late⟩,pick ⟨w.guest,.late⟩⟩
    have l := NativeGraftWords.live_slot q limit δ pos pick below (⟨w.host,.hard⟩ : Address N)
    have r := NativeGraftWords.live_slot q limit δ pos pick below (⟨w.guest,.late⟩ : Address N)
    have onA := (NativeMemoryCopies.native_live G older.placement scope a l).1
    have onZ := (NativeMemoryCopies.native_live G older.placement scope z r).1
    exact ⟨NativeCopiedRows.compiled_wake T (P).guard (L).placement (L).permits selected.1 _ _ onA onZ,
      NativeMemoryOperating.hook q P D δ ε δ.coe_nonneg (NativeGraftWords.all_shapes q limit δ pos) w selected.1 _ _ l r paid⟩

theorem common (ep : 0≤ε) :
    ∃pick : Address N→Fin K,pick src=start ∧ ∀e,active q P e → Nonempty (path q P old δ e.tail) →
      match e with
      | .original id op => variant q limit δ pos ε pick id op
      | .host w => hook q limit δ pos ε pick w := by
  obtain ⟨pick,initial,_,offered⟩ := with_slots q limit δ pos ε ep
  exact ⟨pick,initial,offered⟩

end UndirectedSSSP.NativeGraftRegistration
