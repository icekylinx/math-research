import NativeSubatomCutClasses

/-! One measured two-pass spanning forest for all reversible ordinary
rows. Its linear number of accepted original arc indices realizes the
internal component names simultaneously at every downward price cut. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomInternalForest
open scoped NNReal
open OriginalSSSP (Edges)
open NativeLocalGatePass (Price)
open NativeSubatomGateRows (edges ranks E)
open TruncatedPrim (Connected)
open LocalArms (Uses)
open Bottleneck (Path)
open NativeBareComponents (block)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "rank" => ranks es conn s j
local notation "flag" => NativeGateBlockSweep.flags net rank

def ids := let bits := flag
  (List.finRange (E es conn s j)).filter bits.get

abbrev Id := Fin (ids es conn s j).length
def originals := (ids es conn s j).toArray.toVector
def graph : Edges (4*n) (ids es conn s j).length :=
  let g := net
  (originals es conn s j).map g.get

theorem read (i : Id es conn s j) : (graph es conn s j).get i=(net).get ((originals es conn s j).get i) :=
  Vector.getElem_map _ i.isLt

theorem named (i : Fin (E es conn s j)) : (∃k,(originals es conn s j).get k=i) ↔
    (rank).get ((net).get i).left=(rank).get ((net).get i).right := by
  change (∃k,(ids es conn s j).get k=i) ↔ _
  rw [←List.mem_iff_get,ids,List.mem_filter]
  simp only [List.mem_finRange,true_and]
  rw [show (flag).get i=decide ((rank).get ((net).get i).left=(rank).get ((net).get i).right) from Vector.getElem_map _ i.isLt]
  simp

def selected := let original := originals es conn s j
  (NativeTwoPass.selected (graph es conn s j)).map original.get

theorem count : (selected es conn s j).length≤4*n := by
  rw [selected,List.length_map]
  exact NativeLocalBase.size _

theorem work : NativeTwoPass.measured (graph es conn s j)≤
    1200*((8*m+4*n)+(4*n+3)*Accounting.bits (NativeTwoPass.budget (4*n+1))) := by
  apply (NativeTwoPass.measured_le _).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  have ni : (ids es conn s j).length≤E es conn s j := (List.length_filter_le ..).trans_eq List.length_finRange
  have no : E es conn s j≤(NativeSubatomProgram.rows es conn s j).length := List.length_filter_le ..
  exact ni.trans (no.trans (NativeSubatomProgram.row_count ..))

def Kept (allow : Price→Bool) (x y : Fin (4*n)) :=
  ∃i∈selected es conn s j,Uses net x i y ∧ allow (((net).get i).weight:Price)=true

theorem cut (allow : Price→Bool) (down : ∀{a b},a≤b → allow b=true → allow a=true) (x y : Fin (4*n)) :
    Path (Kept es conn s j allow) x y ↔
      block net (NativeSubatomCutOrder.inside es conn s j allow) x=block net (NativeSubatomCutOrder.inside es conn s j allow) y := by
  let ids_ := originals es conn s j
  let g := graph es conn s j
  have same (u v : Fin (4*n)) (k : Id es conn s j) : Uses g u k v ↔ Uses net u (ids_.get k) v := by
    constructor <;> rintro ⟨e,h,c,p⟩ <;> refine ⟨e,?_,?_,p⟩
    · exact congrArg some (read es conn s j k).symm |>.trans h
    · simpa only [show g.get k=(net).get (ids_.get k) from read ..] using c
    · exact congrArg some (read es conn s j k) |>.trans h
    · simpa only [show g.get k=(net).get (ids_.get k) from read ..] using c
  have normal : ∀u v, Kept es conn s j allow u v ↔ HandledSpanningForest.Step g (fun w => allow (w:Price)=true) u v := by
    intro u v
    constructor
    · rintro ⟨i,mem,edge,cheap⟩
      obtain ⟨k,kept,rfl⟩ := List.mem_map.mp mem
      rw [NativeTwoPass.same_handles] at kept
      exact ⟨k,kept,(same u v k).mpr edge,(read es conn s j k).symm ▸ cheap⟩
    · rintro ⟨k,kept,edge,cheap⟩
      exact ⟨_,List.mem_map.mpr ⟨k,NativeTwoPass.same_handles g ▸ kept,rfl⟩,(same u v k).mp edge,(read es conn s j k) ▸ cheap⟩
  have full (u v : Fin (4*n)) :
      (∃k,Uses g u k v ∧ allow ((g.get k).weight:Price)=true) ↔
        NativeBareComponents.Step net (NativeSubatomCutOrder.inside es conn s j allow) u v := by
    constructor
    · rintro ⟨k,edge,cheap⟩
      refine ⟨ids_.get k,(same u v k).mp edge,?_⟩
      rw [show (NativeSubatomCutOrder.inside es conn s j allow).get (ids_.get k)=_ from Vector.getElem_map _ (ids_.get k).isLt]
      apply Bool.and_eq_true_iff.mpr
      change allow (((net).get (ids_.get k)).weight:Price)=true ∧ _
      exact ⟨(read es conn s j k) ▸ cheap,decide_eq_true ((named es conn s j _).mp ⟨k,rfl⟩)⟩
    · rintro ⟨i,edge,enabled⟩
      rw [show (NativeSubatomCutOrder.inside es conn s j allow).get i=_ from Vector.getElem_map _ i.isLt] at enabled
      obtain ⟨cheap,ranksEq⟩ := Bool.and_eq_true_iff.mp enabled
      obtain ⟨k,hit⟩ := (named es conn s j i).mpr (of_decide_eq_true ranksEq)
      obtain rfl := hit
      exact ⟨k,(same u v k).mpr edge,(read es conn s j k).symm ▸ cheap⟩
  rw [NativeBareComponents.connected]
  calc
    _ ↔ Path (HandledSpanningForest.Step g (fun w => allow (w:Price)=true)) x y :=
      ⟨Path.mono (fun h => (normal _ _).mp h),Path.mono (fun h => (normal _ _).mpr h)⟩
    _ ↔ _ := (HandledSpanningForest.threshold g _ (fun h => down (WithTop.coe_le_coe.mpr h))).trans
      ⟨Path.mono (fun h => (full _ _).mp h),Path.mono (fun h => (full _ _).mpr h)⟩

end UndirectedSSSP.NativeSubatomInternalForest
