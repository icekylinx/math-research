import NativeMemoryPassiveVariants

/-! At the paper's fixed memory coefficients the actual graft registers
all selected passive variants on one common old source-compatible choice.
Their exact adjusted key pays every copied predecessor on the native clocks. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftPassivePrices
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address)
open NativeCopiedRows (Registered)
open NativeMemoryRegistration (raw)
open NativeMemoryJobs (capacity)
open NativeOldRegistration (base)
open NativeGraftWords (forest)
open NativeFiberSelectedPaths (active path)
open NativeMemoryCopies (row)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : NativeGraftWords.ServiceForest)
def delta : ℝ≥0 := 1/786432
def epsilon : ℝ := 1/65536
theorem positive : 0<delta := by norm_num [delta]
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "D" => forest q limit delta positive
local notation "K" => capacity q D
local notation "old" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "start" => (0 : Fin K)
local notation "src" => (⟨q.source,.hard⟩ : Address N)
local notation "L" => raw q P D delta epsilon start
local notation "ops" => NativeRoles.operations E T (P).guard

def prices (pick : Address N→Fin K) (id : Nat) (op : NativeRoles.Operation E) := ∀
    (j : Fin (G).bodyCount), (G).owner.get op.tail.site=some j → (G).owner.get op.head.site=some j →
    op.tail.role.real=false → op.head.role.real=false →
    ∀v∈NativeBodyMemory.operationVariants G M op, v.band.direction=.passive → ∀ launch : Fin 2,
      let z : Registered E K := ⟨id,op,pick (base op.tail),pick (base op.head),pick (base op.tail)⟩
      ∃ a b k : Fin 2, let r := row z a b k
        r∈NativeCopiedRows.register ops (L).placement (L).permits ∧
        NativeMemoryCopies.read M r.tail=some v.band.tail ∧ NativeMemoryCopies.read M r.head=some v.band.head ∧
        (op.dispatch=.ready → k=launch) ∧ (∀dest,op.dispatch=.terminal dest → k=launch) ∧
        NativeMemoryPassiveVariants.Paid q P D delta epsilon r

private theorem tracked {r : NativeRoles.Role} (v : r.real=false) : NativeMemoryCopies.tracks r=true := by
  cases r <;> simp_all [NativeRoles.Role.real,NativeMemoryCopies.tracks]

theorem with_slots :
    ∃pick : Address N→Fin K,pick src=start ∧ (∀v,pick v≤(old).last v) ∧ ∀e,active q P e → Nonempty (path q P old delta e.tail) →
      match e with
      | .original id op => NativeGraftRegistration.variant q limit delta positive epsilon pick id op ∧ prices q limit pick id op
      | .host w => NativeGraftRegistration.hook q limit delta positive epsilon pick w := by
  obtain ⟨pick,source,below,compiled⟩ := NativeGraftRegistration.with_slots q limit delta positive epsilon (by norm_num [epsilon])
  refine ⟨pick,source,below,?_⟩
  intro e selected reached
  have offered := compiled e selected reached
  cases e with
  | host w => exact offered
  | original id op =>
    refine ⟨offered,?_⟩
    intro j oa ob vx vy v gen pass launch
    obtain ⟨a,b,k,stored,left,right,_,_,ready,terminal,_,_⟩ := offered v gen launch
    refine ⟨a,b,k,stored,left (tracked vx),right (tracked vy),ready,terminal,?_⟩
    exact NativeMemoryPassiveVariants.actual q P D delta epsilon delta.coe_nonneg (by norm_num [delta])
      (by norm_num [epsilon]) (by norm_num [epsilon,delta]) (by norm_num [NativeRadialCompiler.parameters])
      (NativeGraftWords.all_shapes q limit delta positive) start _ stored j oa ob vx vy v gen pass left right

theorem common :
    ∃pick : Address N→Fin K,pick src=start ∧ ∀e,active q P e → Nonempty (path q P old delta e.tail) →
      match e with
      | .original id op => NativeGraftRegistration.variant q limit delta positive epsilon pick id op ∧ prices q limit pick id op
      | .host w => NativeGraftRegistration.hook q limit delta positive epsilon pick w := by
  obtain ⟨pick,source,_,offered⟩ := with_slots q limit
  exact ⟨pick,source,offered⟩

end UndirectedSSSP.NativeGraftPassivePrices
