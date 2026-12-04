import NativeBranchEvaluation
import NativeLargeInternalRows
import NativeAtomAssembly
import NativeDistortedBank

/-! Materialize the positive, numbered induced graph of each recursive
subatom. Its vertices are the actual copy slots, and each undirected
row keeps its originating directed arc. Defining edges of the saved
union tree supply connectivity before invoking the ordinary compiler. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeSubatomGraph
open scoped NNReal
open OriginalSSSP (Edges)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node directory state)
open NativeWideBlocks (index price)
open LocalCopies (Arc)
open Bottleneck (Path)
open TruncatedPrim (Connected)
set_option quotPrecheck false
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)

def auxiliary := NativeBranchEvaluation.result (NativeAuxiliaryForest.input p pos)

variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable {r : Fin (4*n)} {t : Node n m} (stored : (state p pos out).trees.get r=some t)
def block := NativeAtomBlock.build (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t stored
local notation "part" => block p pos out stored
local notation "raw" => NativeLargeInternalRows.rows p pos out r

def originals : Vector (Arc n m) (raw).length := ⟨(raw).toArray,List.size_toArray⟩

def graph : Edges (part).size (raw).length :=
  let b := part
  (originals p pos out (r:=r)).map (fun a => ⟨b.index (index a.tail),b.index (index a.head),price es a⟩)
local notation "edges" => graph p pos out stored
local notation "arc" => (originals p pos out (r:=r)).get

theorem get (i : Fin (raw).length) : (edges).get i=
    ⟨(part).index (index (arc i).tail),(part).index (index (arc i).head),price es (arc i)⟩ := Vector.getElem_map _ _

theorem numbered (i : Fin (raw).length) : ∃j,(arc i).id=some j ∧ LocalArms.Uses es (arc i).tail.site j (arc i).head.site ∧
    ((edges).get i).weight=(es.get j).weight := by
  rw [get]
  exact NativeLargeInternalRows.row p pos out stored (a:=arc i) (List.get_mem (raw) i)

theorem positive (i : Fin (raw).length) : 0<((edges).get i).weight := by
  obtain ⟨j,_,_,eq⟩ := numbered p pos out stored i
  exact eq ▸ pos j

theorem bounded : (part).size≤4*NativeLargePivots.limit n := by
  have eq := congrArg List.length (NativeAtomBlock.exact (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t stored)
  simp only [Vector.length_toList] at eq
  exact eq ▸ NativeLargeSubatomVolume.bounded p pos out stored

private theorem inside (i : Fin (part).size) : (part).names.get i∈t.leaves := by
  rw [←NativeAtomBlock.exact (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t stored]
  exact List.mem_iff_get.mpr ⟨i.cast (by simp [block]),rfl⟩

private theorem network {x y} (link : NativeDefiningAtoms.Arc t x y) :
    ∃i,LocalArms.Uses (edges) ((part).index x) i ((part).index y) := by
  obtain ⟨e,used,ends⟩ := link
  obtain ⟨a,kept,eq⟩ := NativeLargeSubatoms.original p pos out stored used
  obtain ⟨l,g⟩ := NativeAtomAssembly.endpoints t ((NativeLargeSubatoms.valid p pos out).joined _ _ stored) e used
  subst e
  have here := (NativeLargeInternalRows.resident p pos out stored a).mpr
    ⟨((NativeLargeSubatoms.selected p pos out a).mp kept).1,l,g⟩
  obtain ⟨i,atI⟩ := List.mem_iff_get.mp here
  have same : arc i=a := atI
  have read := get p pos out stored i
  rw [same] at read
  refine ⟨i,⟨_,rfl,rfl,?_⟩⟩
  rw [read]
  rcases ends with ⟨src,dst⟩|⟨src,dst⟩
  · exact .inl ⟨congrArg (part).index src,congrArg (part).index dst⟩
  · exact .inr ⟨congrArg (part).index src,congrArg (part).index dst⟩

theorem connected : Connected (OriginalLocal.tagged (edges)) := by
  intro cut nonempty proper
  obtain ⟨x,first⟩ := nonempty
  obtain ⟨y,last⟩ : ∃y,y∉cut := by
    by_contra! all
    exact proper (Finset.eq_univ_iff_forall.mpr all)
  have path := NativeDefiningAtoms.connected t ((NativeLargeSubatoms.valid p pos out).joined _ _ stored)
    (inside p pos out stored x) (inside p pos out stored y)
  have lift {u v} (walk : Path (NativeDefiningAtoms.Arc t) u v) :
      Path (fun a b => ∃i,LocalArms.Uses (edges) a i b) ((part).index u) ((part).index v) := by
    induction walk with
    | nil => exact .nil _
    | cons e _ ih => exact .cons (network p pos out stored e) ih
  have route := lift path
  rw [NativeAtomBlock.Block.index_name,NativeAtomBlock.Block.index_name] at route
  obtain ⟨u,v,yes,no,i,⟨row,hit,_,dir⟩⟩ := Kruskal.path_crosses (s:=fun i => decide (i∈cut)) route (by simp [first]) (by simp [last])
  obtain rfl := Option.some.inj hit
  rcases dir with ⟨l,r⟩ | ⟨l,r⟩
  · refine ⟨(i,false),?_,?_⟩
    · change ((edges).get i).left∈cut; rw [l]; exact of_decide_eq_true yes
    · change ((edges).get i).right∉cut; rw [r]; exact of_decide_eq_false no
  · refine ⟨(i,true),?_,?_⟩
    · change ((edges).get i).right∈cut; rw [r]; exact of_decide_eq_true yes
    · change ((edges).get i).left∉cut; rw [l]; exact of_decide_eq_false no

end UndirectedSSSP.NativeLargeSubatomGraph
