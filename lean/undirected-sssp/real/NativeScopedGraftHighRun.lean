import NativeScopedGraftHighHop
/-! Physical service of a backward-selected sentinel. The active bound
is evaluated with its actual memory, while the independently selected
passive ticket is ready in the serving callback's real pre-bank. -/
noncomputable section
set_option maxHeartbeats 4200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeScopedGraftHighRun
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeMemoryJobs (Handle capacity roster)
open NativeMemoryCopies (old bottom)
open NativeMemoryProgram (program)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeGraftLowClocks (Chosen actual)
open NativeScopedGraftEntryPayment (Received)
open NativeGraftPassivePaths (Witness)
open NativeSoftBodyObservations (Seen)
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
local notation "D" => NativeGraftWords.forest q limit delta positive
local notation "K" => capacity q D
local notation "L" => program q P D delta epsilon 0
local notation "clock" => NativeMemoryJobs.clock q P D delta epsilon (NativeMemoryRegistration.micro q)
local notation "scope" => NativeMemoryJobs.scope q P D delta epsilon

variable (compare : DecidableLE ℝ)
local notation "O" => Seen q P D delta epsilon 0 compare

open NativeScopedGraftActiveServices (Served)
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
open NativeScopedGraftHighHop (price)
open NativeSoftDemand (HighRun)
open OriginalOutput (Walk OriginalWalk IsDistance)
open NativeGraftBackwardsLanes (preceding)

theorem actual {pick : Address N→Fin K} (choose : Chosen q limit pick) {start : Fin N}
    (root : Received q limit compare pick start) (j : Fin (G).bodyCount) (x : Fin N)
    (prefix_ : Protected (Seed start) (Leg G j) ⟨x,.receipt⟩)
    (first : ∀ (b : Handle q D) (past : Band ℝ), Named q limit pick x b past →
      Served q limit compare pick j b (price q x past))
    {y : Fin N} {w : ℝ≥0} (route : HighRun G (NativeSoftBudgets.classifier G (label q)).low j x y w)
    (tight : label q x+w=label q y) :
    Protected (Seed start) (Leg G j) ⟨y,.receipt⟩ ∧
      ∀ (b : Handle q D) (past : Band ℝ), Named q limit pick y b past →
        Served q limit compare pick j b (price q y past) := by
  induction route with
  | nil => exact ⟨prefix_,first⟩
  | @snoc u v d z i prev edge inside ih =>
    let last : OriginalWalk (OriginalRows.graph E) u v (0+z) := .snoc .nil edge trivial
    have endBest : IsDistance (OriginalRows.graph E) q.source v ((label q x+d)+z) := by
      rw [add_assoc,tight];exact NativeCopiedBoundary.metric q v
    have single : OriginalWalk (OriginalRows.graph E) u v z := by simpa only [zero_add] using last
    have prevBest := BodyAssembly.shortest_prefix ((NativeCopiedBoundary.metric q x).1.append prev.forget) single endBest
    have equality : label q x+d=label q u := le_antisymm (prevBest.2 _ (NativeCopiedBoundary.metric q u).1)
      ((NativeCopiedBoundary.metric q u).2 _ prevBest.1)
    obtain ⟨protected_,atU⟩ := ih equality
    have now : Protected (Seed start) (Leg G j) ⟨v,.receipt⟩ := .step protected_
      ⟨inside.1,inside.2.1,.inr rfl,.inl rfl,⟨i,edge⟩,_,prevBest,endBest⟩
    refine ⟨now,?_⟩
    intro b past dest
    have ox : (G).owner.get u=some j := by simpa only [NativeRoles.table_read] using inside.1.2
    have oy : (G).owner.get v=some j := by simpa only [NativeRoles.table_read] using inside.2.1.2
    obtain ⟨e,stored,weight,ends⟩ := edge
    have wz : ((E).get i).weight=z := (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans weight
    have incident : Incident (OriginalRows.graph E) i u ((E).get i).weight v := ⟨e,stored,weight.trans wz.symm,ends⟩
    obtain ⟨next,own,a,named⟩ := preceding q limit choose u v ((E).get i).weight j ox oy b past dest
    have deltaZ : label q u+((E).get i).weight=label q v := by rw [←equality,add_assoc,wz,tight]
    exact NativeScopedGraftHighHop.actual q limit compare choose root j i incident deltaZ ox oy inside.2.2 now a b past next own
      dest named (atU a _ named)

end UndirectedSSSP.NativeScopedGraftHighRun
