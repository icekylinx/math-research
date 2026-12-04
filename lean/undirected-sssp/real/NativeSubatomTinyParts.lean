import NativeSubatomMeshCut
import NativeSubatomTinyGeometry

/-! Compact the actual strict-low edges of the sparse reversible forest.
Every resulting component has fewer than four times the pivot budget.
At a zero-radius copy the strict graph is a singleton, so zero-price
parallel rows do not change this estimate. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomTinyParts
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block owner base)
open NativeSubatomGateRows (edges originals)
open NativeSubatomTinyGeometry (Raw)
open NativeSubatomGateGeometry (radius)
open NativeSubatomMeshCut (cuts)
open NativeWideBlocks (decode index price)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "own" => owner es conn s j
local notation "kept" => NativeSubatomInternalForest.selected es conn s j
local notation "cut" => cuts es conn s j

def original := (kept).toArray.toVector
def graph := let g := net
  (original es conn s j).map (fun i => g.get i)
local notation "G" => graph es conn s j

def mask :=
  let homes := (NativeBareComponents.partition net (NativeGateBlockSweep.flags net (NativeSubatomGateRows.ranks es conn s j))).2.owner
  let cutoff := cut
  (G).map fun e => decide (e.weight<cutoff.get (homes.get e.left))
local notation "sel" => mask es conn s j
abbrev Tiny := NativeBareComponents.Block (graph es conn s j) (mask es conn s j)
abbrev points := NativeBareComponents.groups (graph es conn s j) (mask es conn s j)
local notation "step" => NativeBareComponents.Step G sel

theorem physical (i : Fin (NativeSubatomGateRows.E es conn s j)) (limit : ℝ≥0)
    (cheap : ((net).get i).weight<limit) :
    Path (Raw es limit) (decode ((net).get i).left).site (decode ((net).get i).right).site := by
  let a := (originals es conn s j).get i
  have used : a∈NativeSubatomGateRows.ordinary es conn s j := List.get_mem _ i
  rw [NativeSubatomGateRows.get] at cheap ⊢
  simp only [NativeWideBlocks.decode_index]
  change price es a<limit at cheap
  rcases NativeSubatomGateGeometry.physical es conn s j a (List.mem_filter.mp used).1 with ⟨_,same⟩|⟨k,id,inc⟩
  · exact same ▸ .nil _
  · rw [price,id,Option.elim_some] at cheap
    exact .cons ⟨k,inc,cheap⟩ (.nil _)

theorem advance {x y : Fin (4*n)} (hop : step x y) : own x=own y ∧
    0<(cut).get (own x) ∧ Path (Raw es ((cut).get (own x))) (decode x).site (decode y).site := by
  obtain ⟨k,⟨e,read,_,inc⟩,allowed⟩ := hop
  obtain rfl := Option.some.inj read
  let i := (original es conn s j).get k
  have remap : (G).get k=(net).get i := Vector.getElem_map _ k.isLt
  have same := NativeSubatomBlockWindows.tied es conn s j (show i∈kept from List.get_mem _ k)
  have test : (sel).get k=decide (((G).get k).weight<(cut).get (own ((G).get k).left)) := Vector.getElem_map _ k.isLt
  have cheap := of_decide_eq_true (test.symm.trans allowed)
  rw [remap] at cheap inc
  have forward := physical es conn s j i _ cheap
  obtain ⟨l,r⟩|⟨l,r⟩ := inc
  · subst x;subst y
    exact ⟨same,zero_le.trans_lt cheap,forward⟩
  · subst x;subst y
    rw [←same]
    exact ⟨rfl,zero_le.trans_lt cheap,Kruskal.reverse_path (fun ⟨k,h,lo⟩ => ⟨k,h.reverse,lo⟩) forward⟩

theorem project {x y : Fin (4*n)} (walk : Path step x y) :
    own x=own y ∧ Path (Raw es ((cut).get (own x))) (decode x).site (decode y).site := by
  induction walk with
  | nil => exact ⟨rfl,.nil _⟩
  | cons h _ ih =>
    obtain ⟨eq,_,step_⟩ := advance es conn s j h
    exact ⟨eq.trans ih.1,step_.append (eq.symm ▸ ih.2)⟩

theorem count (c : Tiny es conn s j) : ((points es conn s j).get c).length<4*NativeLocalPivots.limit n := by
  let x := (NativeBareComponents.partition G sel).2.roots.get c
  let xs := (points es conn s j).get c
  let r := radius es conn s (decode x).site
  let t := (cut).get (own x)
  have start : NativeBareComponents.block G sel x=c := (NativeRadialSCC.valid _).root c
  have walk (y : Fin (4*n)) (mem : y∈xs) : Path step x y := (NativeBareComponents.connected ..).mp
    (start.trans ((NativeBareComponents.group_at ..).mp mem).symm)
  have bound : t≤r := (NativeSubatomMeshCut.range es conn s j _).1.trans (NativeSubatomBlockRadii.span es conn s j x).1
  have unique := NativeBareComponents.unique G sel c
  by_cases pos : 0<r
  · exact NativeSubatomTinyGeometry.small es conn s _ t pos bound xs unique
      (fun y mem => (project es conn s j (walk y mem)).2)
  · have single {y : Fin (4*n)} (mem : y∈xs) : x=y := by
      cases walk y mem with
      | nil => rfl
      | cons e _ => exact False.elim (pos ((advance es conn s j e).2.1.trans_le bound))
    have subs : xs⊆[x] := fun y mem => List.mem_singleton.mpr (single mem).symm
    have tiny := unique.length_le_of_subset subs
    have b := NativeLocalPivots.limit_pos n
    change xs.length<_
    simp only [List.length_singleton] at tiny
    change xs.length≤1 at tiny
    omega

end UndirectedSSSP.NativeSubatomTinyParts
