import NativeOrdinarySpanningHeader
import NativeLargeSubatomGraph

/-! All leaves of a saved large subatom have one actual shadow gate.
Each union edge used to span that atom is strictly below this gate,
even if other resident numbered rows are much heavier. Therefore any
rounded finite cap above half the gate supplies the ordinary service
with its light spanning graph. An infinite gate uses a finite bound on
the local row weights. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeServiceCaps
open scoped NNReal
open NativeLargePivots (Stage)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargeSubatoms (Node state directory)
open NativeLargeSubatomGraph (block graph)
open NativeLargeGateSeeds (gates input)
open NativeWideBlocks (index price)
open Bottleneck (Path)
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable {r : Fin (4*n)} {t : Node n m} (stored : (state p pos out).trees.get r=some t)

local notation "part" => block p pos out stored
local notation "edges" => graph p pos out stored
local notation "G" => input p pos out
local notation "gates_" => gates p pos out
local notation "raw" => NativeLargeInternalRows.rows p pos out r
local notation "x₀" => (part).names.get ⟨0,(part).positive⟩

def gate := (gates_).get x₀

theorem inside (i : Fin (part).size) : (part).names.get i∈t.leaves := by
  rw [←NativeAtomBlock.exact (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t stored]
  exact List.mem_iff_get.mpr ⟨i.cast (by simp [block]),rfl⟩

theorem common {x : Fin (4*n)} (atX : x∈t.leaves) :
    (gates_).get x=gate p pos out stored := by
  have walk := (NativeLargeSubatoms.materialized p pos out x x₀).mpr
    ⟨r,t,stored,atX,inside p pos out stored ⟨0,(part).positive⟩⟩
  let faces := NativeLargeGateSeeds.seeds p pos out
  have geom : ShadowCompiler.Geometry G := NativeLargeGateGeometry.geometry p pos out faces.1 faces.2
  have together := ShadowCompiler.atom_data G geom ⊤ ((ThresholdComponents.components_iff _ _ _).mpr walk)
  rw [NativeLargeGateSeeds.read,gate,NativeLargeGateSeeds.read]
  exact together.val

theorem treeEdge {x y} (link : NativeDefiningAtoms.Arc t x y) :
    ∃i,LocalArms.Uses edges ((part).index x) i ((part).index y) ∧
      (((edges).get i).weight:NativeLargeGateGeometry.Price)<gate p pos out stored := by
  obtain ⟨e,used,ends⟩ := link
  obtain ⟨a,kept,eq⟩ := NativeLargeSubatoms.original p pos out stored used
  obtain ⟨l,g⟩ := NativeAtomAssembly.endpoints t ((NativeLargeSubatoms.valid p pos out).joined _ _ stored) e used
  subst e
  change index a.tail∈t.leaves at l
  change index a.head∈t.leaves at g
  obtain ⟨listed,allowed⟩ := (NativeLargeSubatoms.selected p pos out a).mp kept
  have here := (NativeLargeInternalRows.resident p pos out stored a).mpr ⟨listed,l,g⟩
  obtain ⟨i,atI⟩ := List.mem_iff_get.mp here
  have member : (NativeLargeSubatomGraph.originals p pos out (r:=r)).get i=a := atI
  have read := NativeLargeSubatomGraph.get p pos out stored i
  rw [member] at read
  have cost : (price es a:NativeLargeGateGeometry.Price)<max (ShadowCompiler.price G (index a.tail)) (ShadowCompiler.price G (index a.head)) := allowed.2.2
  rw [←NativeLargeGateSeeds.read,←NativeLargeGateSeeds.read,common p pos out stored l,common p pos out stored g,max_self] at cost
  refine ⟨i,⟨_,rfl,rfl,?_⟩,?_⟩
  · rw [read]
    rcases ends with ⟨src,dst⟩|⟨src,dst⟩
    · exact .inl ⟨congrArg (part).index src,congrArg (part).index dst⟩
    · exact .inr ⟨congrArg (part).index src,congrArg (part).index dst⟩
  · rw [read]
    exact cost

theorem spanning (q : ℝ≥0) (paid : ∀i : Fin (raw).length,
    (((edges).get i).weight:NativeLargeGateGeometry.Price)<gate p pos out stored → ((edges).get i).weight<2*q) :
    NativeOrdinarySpanningHeader.Spans edges q := by
  intro a b
  have path := NativeDefiningAtoms.connected t ((NativeLargeSubatoms.valid p pos out).joined _ _ stored)
    (inside p pos out stored a) (inside p pos out stored b)
  have lift {x y} (route : Path (NativeDefiningAtoms.Arc t) x y) :
      Path (fun u v => ∃i,LocalArms.Uses edges u i v ∧ ((edges).get i).weight<2*q) ((part).index x) ((part).index y) := by
    induction route with
    | nil => exact .nil _
    | cons e _ ih =>
      obtain ⟨i,incident,cheap⟩ := treeEdge p pos out stored e
      exact .cons ⟨i,incident,paid i cheap⟩ ih
  simpa only [NativeAtomBlock.Block.index_name] using lift path

theorem finite (q g : ℝ≥0) (known : gate p pos out stored=(g:NativeLargeGateGeometry.Price)) (lower : g≤2*q) :
    NativeOrdinarySpanningHeader.Spans edges q := by
  apply spanning p pos out stored q
  intro i cheap
  rw [known,WithTop.coe_lt_coe] at cheap
  exact cheap.trans_le lower

/-- A finite cap above every resident row for the infinite-gate case.
The indexed graph remains unchanged. -/
def ceiling {v e : Nat} (rs : Edges v e) := 1+(rs.toList.map (·.weight)).sum

theorem ceiling_pos {v e : Nat} (rs : Edges v e) : 0<ceiling rs :=
  add_pos_of_pos_of_nonneg (by norm_num) zero_le

theorem at_ceiling {v e : Nat} (rs : Edges v e) (i : Fin e) : (rs.get i).weight<ceiling rs := by
  have bound : (rs.get i).weight≤(rs.toList.map (·.weight)).sum := by
    apply List.single_le_sum (fun _ _ => zero_le)
    apply List.mem_map_of_mem (f:=fun a : OriginalOutput.Edge (Fin v) ℝ≥0 => a.weight)
    exact List.mem_iff_get.mpr ⟨i.cast (by simp),rfl⟩
  unfold ceiling
  exact bound.trans_lt (lt_add_of_pos_left _ (by norm_num))

theorem infinite : NativeOrdinarySpanningHeader.Spans edges (ceiling edges) := by
  apply spanning p pos out stored
  intro i _
  exact (at_ceiling edges i).trans_le (le_mul_of_one_le_left' (by norm_num))

end UndirectedSSSP.NativeLargeServiceCaps
