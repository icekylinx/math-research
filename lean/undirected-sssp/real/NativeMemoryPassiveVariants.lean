import NativeMemoryPassivePrice
import NativeGraftRegistration

/-! Use the actual legal bands enumerated for a selected passive ordinal.
Each such variant has an installed copied row paid at its exact adjusted
price, with the source-compatible common old address choice. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryPassiveVariants
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw micro)
open NativeMemoryOperating (currentRow)
open NativeMemoryCopies (read bottom tracks row)
open NativeBodyMemory (native move choices)
open NativeCopiedRows (Registered)
open OrderedCuts (Hierarchy)
open NativeOldRegistration (test base)
open MemoryBands (Band advance)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard

def Paid (δ ε : ℝ) (r : currentRow q D) := ∀ d : ℝ≥0,
    let gain := NativeCopiedRows.adjust T (bottom M) r.head (d+((E).get r.op.id).weight)-
      NativeCopiedRows.adjust T (bottom M) r.tail d
    0≤gain ∧ test gain
      (NativeMemoryJobs.clock q p D δ ε (micro q) r.tail) (NativeMemoryJobs.clock q p D δ ε (micro q) r.head)=true

theorem bands (r : currentRow q D) (v : NativeBodyMemory.Variant r.op)
    (gen : v∈NativeBodyMemory.operationVariants G M r.op) (pass : v.band.direction=.passive)
    (j : Fin (geometry q p).bodyCount) (oa : (G).owner.get r.tail.site=some j) (ob : (G).owner.get r.head.site=some j) :
    ∃ past new, v.band.tail=some past ∧ native M r.head.site=some new ∧
      v.band.head=some (advance past new (NativeBodyMemory.longEdge G r.op)) := by
  have law := (NativeBodyMemory.operationVariants_exact G r.op v).mp gen
  have same : NativeBodyMemory.sameBody (G).owner.get r.op.tail.site r.op.head.site=true :=
    (NativeBodyMemory.sameBody_eq ..).mpr ⟨j,oa,ob⟩
  obtain ⟨x,atX,_,_,_⟩ := NativeBodyMemory.geometry_owned G r.tail.site oa
  obtain ⟨y,atY,_,_,_⟩ := NativeBodyMemory.geometry_owned G r.head.site ob
  simp only [NativeBodyMemory.Pair.Legal,pass,same] at law
  have first : v.band.tail∈choices M r.tail.site := law.1
  simp only [choices,atX] at first
  obtain ⟨past,_,got⟩ := List.mem_map.mp first
  have last : v.band.head=move M true (NativeBodyMemory.longEdge G r.op) r.head.site v.band.tail := law.2
  refine ⟨past,y.1.band,got.symm,by simp [native,atY],?_⟩
  simpa only [←got,move,native,atY,Option.map_some,Bool.true_eq,ite_true] using last

private theorem tracked {a : NativeRoles.Role} (virt : a.real=false) : tracks a=true := by
  cases a <;> simp_all [NativeRoles.Role.real,tracks]

theorem actual (δ ε : ℝ) (dp : 0≤δ) (dc : δ≤1/786432) (ec : ε≤1/65536) (gap : 12*δ≤ε)
    (guard : 1≤p.guard) (shape : ∀i,Hierarchy (D.trees i)) (source : Fin (capacity q D)) (r : currentRow q D)
    (stored : r∈NativeCopiedRows.register ops (raw q p D δ ε source).placement (raw q p D δ ε source).permits)
    (j : Fin (geometry q p).bodyCount) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (vx : r.tail.role.role.real=false) (vy : r.head.role.role.real=false) (v : NativeBodyMemory.Variant r.op)
    (gen : v∈NativeBodyMemory.operationVariants G M r.op) (pass : v.band.direction=.passive)
    (tailRead : tracks r.tail.role.role=true → read M r.tail=some v.band.tail)
    (headRead : tracks r.head.role.role=true → read M r.head=some v.band.head) : Paid q p D δ ε r := by
  obtain ⟨past,new,tail,nativeBand,head⟩ := bands q p D r v gen pass j ox oy
  exact NativeMemoryPassivePrice.actual q p D δ ε dp dc ec gap guard shape source r stored j ox oy vx vy past new
    ((tailRead (tracked vx)).trans (congrArg some tail)) nativeBand ((headRead (tracked vy)).trans (congrArg some head))

end UndirectedSSSP.NativeMemoryPassiveVariants
