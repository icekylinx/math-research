import NativeMountedExteriorInstall
import NativeMixedGapRead

/-! The primary port of each occupied mounted bin is exactly the original
vertex used by the installed physical clock. Across vacant bins, the prefix
metric charges precisely the selected original road. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMountedTapeCoordinates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Forest Root)
open NativeMountedExteriorInstall (install choices)
open NativeOrdinaryGraftedMetric (table fallbackVertex pick base)
open NativeMixedGapRead (Gap)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p index ε}

variable (f : Forest bank) (eps : 0<ε) (r : Root bank)
local notation "T" => install f eps r
local notation "ncell" => OrderedCuts.rank.lpack (NativeOrdinaryGraftedService.mounted r)

def tags (r : Root bank) := (table r).toList.map fun block => block.head?.map Prod.fst

theorem size : (tags r).length=ncell := by simp [tags]

def coordinate (i : Fin ncell) : Fin ((T).sheet.length+1) :=
  ⟨i.val+1,by have h := (T).extent;omega⟩

private theorem tag (i : Fin ncell) :
    (tags r).get ⟨i.val,by rw [size];exact i.isLt⟩=((table r).get i).head?.map Prod.fst := by
  simp [tags,List.get_eq_getElem];rfl

theorem primary (i : Fin ncell) (v : Vertex q) (d : Fin 4) (occupied : ((T).bins.get i).head?=some (v,d)) :
    (T).sheet.labels.get (coordinate f eps r i)=v := by
  let j : Fin (tags r).length := ⟨i.val,by rw [size];exact i.isLt⟩
  have yes : (tags r).get j=some v := (tag r i).trans (by change ((T).bins.get i).head?.map Prod.fst=some v;rw [occupied];rfl)
  change (NativeRetimeMixedService.stops (fallbackVertex q) (tags r)).get j.succ=v
  rw [NativeMixedGapRead.step,yes]
  rfl

local notation "paid" => pick (base q) (NativeOrdinaryBoundaryMetric.buckets (choices f eps))

theorem crossing (i j : Fin ncell) (v w : Vertex q) (d e : Fin 4)
    (left : ((T).bins.get i).head?=some (v,d)) (right : ((T).bins.get j).head?=some (w,e))
    (lt : i<j) (blank : ∀k : Fin ncell,i<k→k<j→((T).bins.get k).head?=none) :
    NativeOrdinaryGraftedMetric.metric (T) (coordinate f eps r i) (coordinate f eps r j)=(paid v w).amount := by
  let index (k : Fin ncell) : Fin (tags r).length := ⟨k.val,by rw [size];exact k.isLt⟩
  have gap : Gap (tags r) (index i) (index j) := by
    refine ⟨lt,?_⟩
    intro u low high
    let k : Fin ncell := ⟨u.val,by rw [←size (r:=r)];exact u.isLt⟩
    change (tags r).get (index k)=none
    rw [show (tags r).get (index k)=_ from tag r k]
    change ((T).bins.get k).head?.map Prod.fst=none
    rw [blank k low high];rfl
  have same : (paid v v).amount=0 := by simp [pick]
  apply NNReal.coe_injective
  exact NativeMixedGapRead.amount (fallbackVertex q) (tags r) (paid) (index i) (index j)
    ((tag r i).trans (by change ((T).bins.get i).head?.map Prod.fst=some v;rw [left];rfl))
    ((tag r j).trans (by change ((T).bins.get j).head?.map Prod.fst=some w;rw [right];rfl)) gap same

end UndirectedSSSP.NativeMountedTapeCoordinates
