import NativeSubatomPhysicalForest

/-! Contract only events whose actual local price is zero. The
materialized rounded price vanishes exactly on those rows, and every
such physical leg also has zero length. The zero-component map keeps
all original state and shadow names, including isolated states. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomZeroNames
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomPhysicalForest (Slot source)
open NativeSubatomMergeEdges (Point Event events)
open NativeMergeHierarchy (Arc)
open NativeSubatomEventOrder (schedule)
open NativeLocalGatePass (Price)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "src" => source es conn s j
local notation "L" => (schedule es conn s j).length

def graph : Edges (4*n+n) L := (src).map fun w => ⟨w.1.tail,w.1.head,w.1.height⟩
def zero := (src).map fun w => decide (w.2=0)
local notation "Z" => zero es conn s j
local notation "G" => graph es conn s j
abbrev Cell := NativeBareComponents.Block (graph es conn s j) (zero es conn s j)
abbrev cell := NativeBareComponents.block (graph es conn s j) (zero es conn s j)
abbrev groups := NativeBareComponents.groups (graph es conn s j) (zero es conn s j)

theorem seen (i : Slot es conn s j) : ((src).get i).1∈events es conn s j :=
  (NativeSubatomEventStream.source es conn s j _ (List.get_mem _ i)).1

theorem stamp (i : Slot es conn s j) : (Z).get i=true ↔ ((src).get i).1.height=0 := by
  have cap := (NativeSubatomEventStream.source es conn s j ((src).get i) (List.get_mem _ i)).2
  rw [show (Z).get i=_ from Vector.getElem_map _ i.isLt,decide_eq_true_eq]
  change ((src).get i).2=0 ↔ ((src).get i).1.height=0
  rcases cap with ⟨w,h⟩|⟨lo,hi⟩
  · exact ⟨fun _ => w,fun _ => h⟩
  · refine ⟨fun h => ?_,fun w => nonpos_iff_eq_zero.mp (lo.trans_eq w)⟩
    rw [h,mul_zero] at hi
    exact False.elim (zero_le.not_gt hi)

theorem free (i : Slot es conn s j) (cheap : (Z).get i=true) : NativeSubatomPhysicalEdges.length es conn s j ((src).get i).1.id=0 :=
  nonpos_iff_eq_zero.mp ((NativeSubatomPhysicalEdges.physical es conn s j _ (seen es conn s j i)).2.trans_eq ((stamp es conn s j i).mp cheap))

theorem steps (x y : Point n) : NativeBareComponents.Step G Z x y ↔ Arc (events es conn s j) (·=0) x y := by
  constructor
  · rintro ⟨i,⟨e,read,_,ends⟩,low⟩
    obtain rfl := Option.some.inj read
    rw [show (G).get i=_ from Vector.getElem_map _ i.isLt] at ends
    exact ⟨_,seen es conn s j i,(stamp es conn s j i).mp low,ends.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩
  · rintro ⟨e,used,low,ends⟩
    obtain ⟨h,listed⟩ := NativeSubatomEventStream.covers es conn s j e used
    obtain ⟨i,hit⟩ := List.mem_iff_get.mp listed
    change (src).get i=(e,h) at hit
    refine ⟨i,⟨_,rfl,rfl,?_⟩,(stamp es conn s j i).mpr (by rw [hit];exact low)⟩
    have view : (G).get i=⟨e.tail,e.head,e.height⟩ :=
      (show (G).get i=_ from Vector.getElem_map _ i.isLt).trans
        (congrArg (fun z : NativeSubatomEventOrder.Record es conn s j =>
          (⟨z.1.tail,z.1.head,z.1.height⟩ : OriginalOutput.Edge (Point n) ℝ≥0)) hit)
    rw [view]
    exact ends.imp (fun a => ⟨a.1.symm,a.2.symm⟩) (fun a => ⟨a.2.symm,a.1.symm⟩)

theorem exact (x y : Point n) : cell es conn s j x=cell es conn s j y ↔ Path (Arc (events es conn s j) (·=0)) x y := by
  rw [NativeBareComponents.connected]
  exact ⟨Path.mono (fun e => (steps es conn s j _ _).mp e),Path.mono (fun e => (steps es conn s j _ _).mpr e)⟩

theorem pair (i : Slot es conn s j) (low : ((src).get i).2=0) : cell es conn s j ((src).get i).1.tail=cell es conn s j ((src).get i).1.head := by
  apply (exact es conn s j _ _).mpr
  have on_ : (Z).get i=true := (show (Z).get i=_ from Vector.getElem_map _ i.isLt).trans (decide_eq_true low)
  exact .cons ⟨_,seen es conn s j i,(stamp es conn s j i).mp on_,.inl ⟨rfl,rfl⟩⟩ (.nil _)

end UndirectedSSSP.NativeSubatomZeroNames
