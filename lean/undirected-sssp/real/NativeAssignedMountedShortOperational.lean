import NativeAssignedMountedOperational
import NativeAssignedMountedTerminalShort

/-! Short-copy conclusions are proved at an abstract physical forest
before instantiating the input-generated mounted forest. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedShortOperational
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeCopiedReadyRows (Scope proxy)
open NativeMemoryCopies (old read)
open NativeMemoryOperating (currentRow)
open NativeBodyMemory (radius native)
open NativeOldRegistration (test)
open MemoryBands (Band advance)
open NativeGraftPassivePrices (delta epsilon)
open NativeMemoryRegistration (micro)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (guard : 1≤p.guard)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "cfg" => NativeAssignedQuotedConfiguration.configuration q p D delta seed inside delta.coe_nonneg guard epsilon (micro q) (NativeMemoryRegistration.micro_positive q)
local notation "L" => NativePreparedQuotedLayout.raw q p D (cfg)
local notation "clock" => (cfg).family.clock
local notation "kept" => NativeCopiedRows.register (NativeRoles.operations E T p.guard) (L).placement (L).permits

abbrev Free (r : currentRow q D) (a : Handle q D) : Prop :=
  test 0 (clock a) (clock r.head)=true

abbrev Shared (r : currentRow q D) (a : Handle q D) : Prop :=
  (clock a).tree=(clock r.head).tree ∧ (cfg).family.scope a=(cfg).family.scope r.head

theorem terminal (r : currentRow q D) (a : Handle q D) (stored : r∈kept)
    (fromReceipt : r.tail.role.role=.receipt) (terminal : r.head.role.role=.early ∨ r.head.role.role=.late)
    (slots : old r.launchSlot=old r.fromSlot) (j : Fin (G).bodyCount)
    (oa : (G).owner.get a.site=some j) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (listed : a∈roster q p D) (launcher : proxy r∈roster q p D) (here : Scope T (L).placement a r)
    (past next : Band ℝ) (own : native M r.tail.site=some next)
    (endBand : read M r.head=some (some past)) (launchBand : read M (proxy r)=some (some (advance past next false)))
    (short : (((E).get r.op.id).weight:ℝ)≤4*max (radius G r.tail.site) (radius G r.head.site))
    (unbroken : next.index<past.index → next.index+1≥past.index ∧ past.segment=next.segment) :
    Free q p D seed inside guard r a :=
  NativeAssignedMountedTerminalShort.actual q p D delta seed inside delta.coe_nonneg guard epsilon
    (by norm_num [delta,epsilon]) r a stored fromReceipt terminal slots j oa ox oy
    listed launcher here past next own endBand launchBand short unbroken

theorem active (r : currentRow q D) (a : Handle q D) (stored : r∈kept)
    (fromReceipt : r.tail.role.role=.receipt) (toSentinel : r.head.role.role=.sentinel)
    (slots : old r.launchSlot=old r.fromSlot) (j : Fin (G).bodyCount)
    (oa : (G).owner.get a.site=some j) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (listed : a∈roster q p D) (launcher : proxy r∈roster q p D) (here : Scope T (L).placement a r)
    (past next : Band ℝ) (own : native M r.tail.site=some next)
    (endBand : read M r.head=some (some past)) (launchBand : read M (proxy r)=some (some (advance past next false)))
    (short : (((E).get r.op.id).weight:ℝ)≤4*max (radius G r.tail.site) (radius G r.head.site))
    (unbroken : next.index<past.index → next.index+1≥past.index ∧ past.segment=next.segment) :
    Shared q p D seed inside guard r a ∨ Free q p D seed inside guard r a :=
  NativeAssignedMountedActiveShort.actual q p D delta seed inside delta.coe_nonneg guard epsilon
    (by norm_num [delta,epsilon]) r a stored fromReceipt toSentinel slots j oa ox oy
    listed launcher here past next own endBand launchBand short unbroken

end UndirectedSSSP.NativeAssignedMountedShortOperational
