import NativeVariableCaps
import NativeCappedClock

/-! Each genuine atom now owns one cached local block, its actual cap,
one selected-tree clock construction and one capped address vector.
All original internal operations are paid at those literal addresses. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableClocks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeVariableCertificates (Node)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Local Operation)
open NativeRadialCompiler (parameters)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 2800000
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => NativeGroupedSolve.geometry q P

structure Output (t : Node q) (ε : ℝ≥0) where
  piece : Local q t
  value : ℝ≥0
  base : NativeAtomClock.Compiled (show (1:ℝ≥0)≤1 from le_rfl) ε value piece.atom
  clock : NativeCappedClock.Clipped ε piece.atom

variable (limit : Nat) (p : NativeVariableCenters.Prepared q (seed q limit) (back q limit))
    (index : NativeAtomCapIndex.Compiled q limit) (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)

def build (ε : ℝ≥0) : Output q t ε :=
  let piece := NativeVariableCenters.compile q p r t read
  let first := piece.block.names.get ⟨0,piece.block.positive⟩
  let value := match index.gate first with
    | none => NativeAtomCeilings.ceiling ε piece.atom
    | some price => if price=0 then 0 else (ε/32)*index.bottom first
  let base := NativeAtomClock.build (show (1:ℝ≥0)≤1 from le_rfl) ε value piece.atom
  let clock := NativeCappedClock.build base (by norm_num [parameters])
  ⟨piece,value,base,clock⟩

theorem piece (ε : ℝ≥0) : (build q limit p index r t read ε).piece=NativeVariableCenters.compile q p r t read := rfl

theorem cap_value (ε : ℝ≥0) :
    (build q limit p index r t read ε).value=NativeVariableCaps.value q limit p index r t read ε := rfl

theorem positive (ε : ℝ≥0) : CompleteNativeGrid.PositiveWidths (build q limit p index r t read ε).clock.tree :=
  (build q limit p index r t read ε).clock.positive

theorem ordered (ε : ℝ≥0) : OrderedCuts.Hierarchy (build q limit p index r t read ε).clock.tree :=
  (build q limit p index r t read ε).clock.ordered

theorem covered (ε : ℝ≥0) (e : Operation q) (present : e∈NativeVariableCenters.occurrences q)
    (inside : e.fromPort∈t.leaves ∧ e.toPort∈t.leaves) :
    let out := build q limit p index r t read ε
    OrderedCuts.permits (e.demand.fee ε (P).guard (NativeRoles.table G))
      (out.clock.addresses.get (out.piece.block.index e.fromPort))
      (out.clock.addresses.get (out.piece.block.index e.toPort)) := by
  let out := build q limit p index r t read ε
  obtain ⟨f,saved,semantic,left,right⟩ := NativeVariableCenters.covered q p r t read e present inside
  have fromIndex : out.piece.block.index e.fromPort=f.fromPort := by
    rw [←left]
    exact out.piece.block.index_name _
  have toIndex : out.piece.block.index e.toPort=f.toPort := by
    rw [←right]
    exact out.piece.block.index_name _
  change OrderedCuts.permits _ (out.clock.addresses.get _) (out.clock.addresses.get _)
  rw [fromIndex,toIndex,←semantic]
  exact out.clock.legal f saved

theorem size (ε : ℝ≥0) : (build q limit p index r t read ε).piece.block.size=t.leaves.length := by
  have names := congrArg List.length (build q limit p index r t read ε).piece.names
  simpa only [Vector.length_toList] using names

end UndirectedSSSP.NativeVariableClocks
