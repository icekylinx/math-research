import NativeFundamentalPrices

/-! One traversal on the supplied surviving owner-tree rows gives both
root bottlenecks and root path lengths in the actual fine quotient. The
source component is identified by a dense bitmap. Every reachable site
uses the physical source as its root, including sites of zero radius. -/
noncomputable section
namespace UndirectedSSSP.NativeBareMetrics

open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk IsDistance)
open ReferenceFineSelection (AuxId armSlot)
open ReferenceFineForest (treeRows)
open NativeBareCorridors (surviving handles bare_get)
open ReferenceFineMetrics (Entry Trail)
open TruncatedPrim (Walk)
open Bottleneck (Path)
open LocalArms (Uses)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "A" => ReferenceRadialAuxiliary.compile out eta positive
local notation "kept" => handles out eta positive limit nonzero
local notation "src" => (F).host 0

def rows : Edges Q (A).size :=
  let hosts := NativeBareCorridors.owners out eta positive limit nonzero
  (A).map (fun e => ⟨hosts.get e.left,hosts.get e.right,e.weight⟩)

theorem rows_eq : rows out eta positive limit nonzero=(F).bare := by
  apply Vector.ext
  intro i hi
  let j : AuxId out eta positive := ⟨i,hi⟩
  change (rows out eta positive limit nonzero).get j=(F).bare.get j
  rw [bare_get]
  have read : (rows out eta positive limit nonzero).get j=⟨(NativeBareCorridors.owners out eta positive limit nonzero).get ((A).get j).left,
      (NativeBareCorridors.owners out eta positive limit nonzero).get ((A).get j).right,((A).get j).weight⟩ := Vector.getElem_map _ j.isLt
  rw [read,NativeBareCorridors.owner_read,NativeBareCorridors.owner_read]

theorem cuts (i : AuxId out eta positive) (h : i∈kept) : Nonempty (NativeFundamentalPrices.Cut (F).bare kept i) := by
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨part⟩ := NativeBareTreeCuts.actual out eta positive limit nonzero j mem
  have folded (j : ReferenceFineForest.ArmIndex out) : (F).bare.get (armSlot out eta positive j)=
      ⟨(F).host ((treeRows out).get j).left,(F).host ((treeRows out).get j).right,((treeRows out).get j).weight⟩ := by
    rw [bare_get,ReferenceFineForest.tree_read]
  refine ⟨⟨part.side,by simpa only [folded] using part.separates,?_,?_⟩⟩
  · intro id known changeSide
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp known
    rw [folded] at changeSide
    rw [folded,folded,part.only l changeSide]
  · intro l changeSide
    exact (folded j) ▸ part.lower l changeSide

private abbrev mask := ExecutableFrontend.sourceMask (F).bare src

def seeds : Fin Q → Bool :=
  let a := (mask out eta positive limit nonzero).bits
  fun x => decide (x=src) || !a.get x

private theorem reaches (x : Fin Q) : ∃a,seeds out eta positive limit nonzero a=true ∧
    Walk (ReferenceMarkedForest.graph (F).bare) kept x a := by
  let active := mask out eta positive limit nonzero
  by_cases live : active.bits.get x=true
  · obtain ⟨w,path⟩ := (active.correct x).mp live
    have route {u v : Fin Q} {cost} (p : OriginalWalk (OriginalSSSP.Graph (F).bare) u v cost) :
        Path (fun a b => ∃i,Uses (F).bare a i b ∧ True) u v := by
      induction p with
      | nil => exact .nil _
      | @snoc a b w h i _ row _ ih =>
        obtain ⟨e,read,price,ends⟩ := row
        obtain rfl := Option.some.inj read
        exact ih.append (.cons ⟨i,⟨_,rfl,rfl,ends⟩,trivial⟩ (.nil _))
    have tree := (NativeBareCorridors.threshold out eta positive limit nonzero (fun _ => True) (fun _ _ => trivial) _ _).mpr (route path)
    refine ⟨src,by simp [seeds],?_⟩
    apply Kruskal.reverse_path (r:=TruncatedPrim.arc (ReferenceMarkedForest.graph (F).bare) kept) _ (tree.mono ?_)
    · rintro a b ⟨⟨i,face⟩,inside,l,r⟩
      exact ⟨(i,!face),inside,by cases face <;> exact r,by cases face <;> exact l⟩
    · rintro a b ⟨i,listed,⟨e,r,_,ends⟩,_⟩
      obtain rfl := Option.some.inj r
      rcases ends with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨(i,false),listed,l,r⟩
      · exact ⟨(i,true),listed,r,l⟩
  · exact ⟨x,by simp [seeds,show (mask out eta positive limit nonzero).bits.get x=false from Bool.eq_false_iff.mpr live],.nil _⟩

def measure {v e : Nat} (rows : Edges v e) (source : Fin v) (ids : List (Fin e)) :=
  let a := (ExecutableFrontend.sourceMask rows source).bits
  let mark := fun x => decide (x=source) || !a.get x
  ReferenceFineMetrics.table rows ids mark

def table := measure (rows out eta positive limit nonzero) src kept

theorem table_eq : table out eta positive limit nonzero=ReferenceFineMetrics.table (F).bare kept (seeds out eta positive limit nonzero) := by
  rw [table,rows_eq]; rfl

theorem complete (x : Fin Q) : ∃rec,(table out eta positive limit nonzero).get x=some rec := by
  rw [table_eq]
  exact ReferenceFineMetrics.table_complete _ _ _ (reaches out eta positive limit nonzero) x

/-- The DFS price interval is determined before any distance computation.
At every actually reachable site it brackets the exact bare distance. -/
theorem bounds {x : Fin Q} {row} (emitted : (table out eta positive limit nonzero).get x=some row) {d : ℝ≥0}
    (best : IsDistance (OriginalSSSP.Graph (F).bare) src x d) :
    row.item.host=src ∧ row.radius≤d ∧ d≤row.length ∧ row.length≤row.item.record.depth*row.radius := by
  rw [table_eq] at emitted
  obtain ⟨_,atX,vs,ds,t,unique⟩ := ReferenceFineMetrics.table_read emitted
  let a := mask out eta positive limit nonzero
  have here : a.active x := (a.correct x).mpr ⟨d,best.1⟩
  have back := ZeroContraction.reverse_walk t.walk
  rw [atX] at back
  have start := a.forward here back
  have actual := t.marked
  have eq : row.item.host=src := by
    simpa only [seeds,show (mask out eta positive limit nonzero).bits.get row.item.host=true from start,
      Bool.not_true,Bool.or_false,decide_eq_true_eq] using actual
  have range := NativeFundamentalPrices.distances t unique (cuts out eta positive limit nonzero)
    (show IsDistance _ row.item.host row.item.record.site d from eq.symm ▸ atX.symm ▸ best)
  exact ⟨eq,range.1,range.2,t.length_le⟩

end UndirectedSSSP.NativeBareMetrics
