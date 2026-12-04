import NativeSubatomMacroOrigins
import NativeSubatomShellSpan

/-! Recover directed ordinary paths from the macro addresses returned
by the two unweighted sweeps. Their shell ranks order every intermediate
point between the actual entry and exit copies. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomMacroPaths
open scoped NNReal
open OriginalSSSP (Edges)
open NativeWideBlocks (decode index)
open NativeSubatomGateRows (edges originals E)
open NativeSubatomGateThreshold (Step)
open NativeSubatomMacroOrigins (endpoint backwards reached)
open NativeRadialEnvelope (Directed)
open TruncatedPrim (Connected)
open NativeLocalGatePass (Price)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "mesh" => NativeSubatomProgram.grid es conn s j
local notation "mac" => (NativeSubatomProgram.q es conn s j).macros.get

private theorem transpose {A : Type*} {r t : A→A→Prop} (turn : ∀{x y},r x y → t y x) {x y}
    (p : Path r x y) : Path t y x := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons (turn e) (.nil _))

theorem dual (rev : Bool) (allow : Price→Prop) (x y : Fin (4*n)) :
    Step es conn s j rev allow x y ↔ Step es conn s j (!rev) allow y x := by
  cases rev <;> constructor <;> rintro ⟨i,l,h,c⟩ <;> exact ⟨i,h,l,c⟩

theorem reverse (rev : Bool) (allow : Price→Prop) {x y}
    (p : Path (Step es conn s j rev allow) x y) : Path (Step es conn s j (!rev) allow) y x :=
  transpose (fun e => (dual es conn s j rev allow _ _).mp e) p

theorem raw (rev : Bool) (x y : Fin (4*n)) : Directed (backwards es conn s j rev) x y ↔
    Step es conn s j rev (fun _ => True) y x := by
  constructor
  · rintro ⟨e,mem,l,r⟩
    obtain ⟨a,inList,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,hit⟩ := List.mem_iff_get.mp inList
    change (originals es conn s j).get i=a at hit
    refine ⟨i,?_,?_,trivial⟩ <;> cases rev <;>
      simp_all only [NativeGateBlockFlow.tail,NativeGateBlockFlow.head,NativeSubatomGateRows.get,NativeWideBlocks.link,
        Bool.false_eq_true,↓reduceIte]
  · rintro ⟨i,l,r,_⟩
    let a := (originals es conn s j).get i
    have mem : a∈NativeSubatomGateRows.ordinary es conn s j := List.get_mem _ i
    refine ⟨_,List.mem_map.mpr ⟨a,mem,rfl⟩,?_,?_⟩ <;> cases rev <;>
      simp_all only [a,NativeGateBlockFlow.tail,NativeGateBlockFlow.head,NativeSubatomGateRows.get,NativeWideBlocks.link,
        Bool.false_eq_true,↓reduceIte]

theorem witness (rev : Bool) (x : Fin (4*n)) (a : LocalCopies.Arc n m) :
    reached es conn s j rev x a ↔ a∈NativeSubatomProgram.rows es conn s j ∧ NativeWideBlocks.reset mac a=true ∧
      Path (Step es conn s j rev (fun _ => True)) (endpoint rev a) x :=
  and_congr_right' (and_congr_right' ⟨transpose (fun e => (raw es conn s j rev _ _).mp e),
    transpose (fun e => (raw es conn s j rev _ _).mpr e)⟩)

theorem ordered {x y : Fin (4*n)} (p : Path (Step es conn s j false (fun _ => True)) x y) :
    NativeWideOrder.rank mesh (decode x)≤NativeWideOrder.rank mesh (decode y) := by
  have names : LocalPlacement.NamesNear es mesh mac := NativeLocalStateBank.names (NativeSubatomProgram.q es conn s j) (NativeDistortedBank.exponent_pos es conn s j)
  have wide : 1<(mesh).factor := by
    rw [NativeLocalStateBank.scale]
    exact one_lt_pow₀ (by norm_num) (NativeDistortedBank.exponent_pos es conn s j).ne'
  induction p with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨i,rfl,rfl,_⟩ := e
    let a := (originals es conn s j).get i
    have actual : a∈NativeSubatomGateRows.ordinary es conn s j := List.get_mem _ i
    rw [NativeSubatomGateRows.all] at actual
    obtain ⟨built,checked⟩ := List.mem_filter.mp actual
    have normal : NativeWideBlocks.reset mac a=false := by simpa using (Bool.and_eq_true_iff.mp checked).1
    have ord := NativeWideOrder.row_order mesh names wide built normal
    apply LE.le.trans _ ih
    simp only [NativeGateBlockFlow.tail,NativeGateBlockFlow.head,NativeSubatomGateRows.get,
      Bool.false_eq_true,↓reduceIte,NativeWideBlocks.decode_index]
    exact ord.elim (fun q => q.le) (fun q => q.1.le)

end UndirectedSSSP.NativeSubatomMacroPaths
