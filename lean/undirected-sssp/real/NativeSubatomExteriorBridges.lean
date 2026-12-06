import NativeSubatomBusinessRows
import NativeBranchLightGraph

/-! Complete the exterior body directly on the compact handles. One
zero route joins each handle to the inward entrance of its own
physical representative. Each retained light input row joins the
inward entrances of its endpoints with its exact physical length.
After contracting the preserved inner bodies these rows span the
single exterior body. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomExteriorBridges
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Link Arc)
open NativeSubatomZeroNames (Cell)
open NativeClockGaps (Route)
open Bottleneck (Path)
set_option quotPrecheck false
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
local notation "C" => Cell es conn s j
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "G" => OriginalSSSP.Graph es

def entrance (x : Fin n) : C := NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native x .inward)
def arrive (x : Fin n) : Route G ((pts).site (entrance es conn s j x)) x 0 :=
  NativeSubatomBusinessRows.approach es conn s j (LocalCopies.native x .inward)

def fee : (Fin m⊕C)→ℝ≥0 := Sum.elim (fun i => (es.get i).weight) (fun _ => 0)

variable {H : Type} (top : H)
def original (i : Fin m) : Link K (Fin m⊕C) H :=
  ⟨entrance es conn s j (es.get i).left,entrance es conn s j (es.get i).right,.inl i,top⟩
def attach (c : C) : Link K (Fin m⊕C) H := ⟨c,entrance es conn s j ((pts).site c),.inr c,top⟩

def bridges := (List.finRange m).map (original es conn s j top)++(List.finRange K).map (attach es conn s j top)

theorem length : (bridges es conn s j top).length=m+K := by simp [bridges]

theorem leg (e : Link K (Fin m⊕C) H) (used : e∈bridges es conn s j top) :
    Nonempty (Route G ((pts).site e.tail) ((pts).site e.head) (fee es conn s j e.id)) := by
  rcases List.mem_append.mp used with row|node
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp row
    let a := es.get i
    have edge : Route G a.left a.right a.weight := .edge i _ ⟨a,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
    change Nonempty (Route G ((pts).site (entrance es conn s j a.left)) ((pts).site (entrance es conn s j a.right)) a.weight)
    exact ⟨by simpa only [zero_add,add_zero] using ((arrive es conn s j a.left).join edge).join (arrive es conn s j a.right).back⟩
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp node
    exact ⟨(arrive es conn s j ((pts).site a)).back⟩

theorem bound (q : ℝ≥0) (pos : 0<q) (light : ∀i,(es.get i).weight<2*q)
    (e : Link K (Fin m⊕C) H) (used : e∈bridges es conn s j top) : fee es conn s j e.id<2*q := by
  rcases List.mem_append.mp used with row|node
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp row
    exact light i
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp node
    exact mul_pos (by norm_num) pos

local notation "E" => bridges es conn s j top
local notation "arc" => Arc E (fun _ => True)
local notation "ep" => entrance es conn s j
theorem connected (x y : C) : Path arc x y := by
  have linked (z : C) : arc z (ep ((pts).site z)) := ⟨attach es conn s j top z,
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange z)),trivial,.inl ⟨rfl,rfl⟩⟩
  let g := OriginalLocal.tagged es
  have follow {u v : Fin n} (walk : TruncatedPrim.Walk g (HandledPrimMST.four g conn).kept u v) :
      Path arc (ep u) (ep v) := by
    induction walk with
    | nil => exact .nil _
    | @cons u t v edge _ ih =>
      obtain ⟨⟨i,rev⟩,_,left,right⟩ := edge
      have root : original es conn s j top i∈E := List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
      have step : arc (ep u) (ep t) := by
        refine ⟨_,root,trivial,?_⟩
        cases rev
        · exact .inl ⟨congrArg ep left.symm,congrArg ep right.symm⟩
        · exact .inr ⟨congrArg ep left.symm,congrArg ep right.symm⟩
      exact .cons step ih
  exact .cons (linked x) ((follow (HandledPrimMST.spanning g conn ((pts).site x) ((pts).site y))).append
    (.cons (linked y).symm (.nil _)))

end UndirectedSSSP.NativeSubatomExteriorBridges
