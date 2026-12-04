import NativeSubatomBandQueries
import NativeGateHeight

/-! The attained bounds of the registered ranges give a global dyadic
predecessor grid with fixed integer fuel. Only positive corridor
families enter the two endpoint sorts. A lookup returns the true global
predecessor, and its price is strictly more than half the request. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomBandGrid
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBandQueries (queries anchors)
open NativeSubatomMacroSpread (factor)
open NativeGateRangeAssembly (Query catalog)
open NativeGatePriceIndex (Family ValidInput)
open ReferenceGateWindows (GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "C" => (NativeSubatomCorridorNames.rows es conn s).length
local notation "K" => factor es conn s j
local notation "probes" => queries es conn s j
local notation "table" => catalog probes

def height := 1+12*(NativeSubatomProgram.q es conn s j).exponent+3*Accounting.bits n

theorem growth : 2*K^12*(n:ℝ≥0)^3≤2^height es conn s j := by
  calc
    _ ≤ 2*K^12*((2:ℝ≥0)^Accounting.bits n)^3 := by gcongr; exact NativeGateHeight.bits_power _
    _ = _ := by
      rw [factor,←pow_mul,←pow_mul,←pow_succ',←pow_add]
      congr 1
      unfold height
      omega

theorem fit : ValidInput (height es conn s j) table := by
  intro i w atW
  obtain ⟨⟨lo,inL,nameL,low⟩,hi,inH,nameH,high⟩ := NativeGateRangeAssembly.catalog_attained probes i w atW
  obtain ⟨pos,increasing,l,_⟩ := NativeSubatomBandQueries.valid es conn s j lo inL
  obtain ⟨_,_,_,h⟩ := NativeSubatomBandQueries.valid es conn s j hi inH
  obtain ⟨lw,a,_,pays⟩ := NativeGateRangeAssembly.catalog_covers probes lo inL
  rw [nameL,atW] at a
  obtain rfl := Option.some.inj a
  rw [nameL,low] at l
  rw [nameH,high] at h
  refine ⟨low ▸ pos,low ▸ increasing.trans pays,?_⟩
  calc
    w.high ≤ K^8*(n:ℝ≥0)^3*(2*K^4*w.low) := h.trans (mul_le_mul_of_nonneg_left l zero_le)
    _ = w.low*(2*K^12*(n:ℝ≥0)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (growth es conn s j) zero_le

def grid := NativeGatePriceIndex.materialize (height es conn s j) table (fit es conn s j)

theorem locate (w : Query C) (present : w∈probes) (p : ℝ≥0) (low : w.lower≤p) (high : p≤w.price) :
    let g := grid es conn s j
    ∃ band loc,g.windows.get w.name=some band ∧
      ReferenceGateWindows.registered g (toLex (p,w.name.val))=some loc ∧ GlobalPred g loc.index p ∧
      p<2*g.value loc.index ∧ band.high.val-band.low.val≤2*height es conn s j+1 ∧
      loc.comparisons≤DyadicTable.bits (band.high.val-band.low.val)+2 := by
  obtain ⟨family,at_,lo,hi⟩ := NativeGateRangeAssembly.catalog_covers probes w present
  obtain ⟨band,loc_,adr,read,prev,width,work⟩ := NativeGatePriceIndex.named_predecessor
    (height es conn s j) table (fit es conn s j) at_ (toLex (p,w.name.val)) rfl (lo.trans low) (high.trans hi)
  have floor_ := NativeGateFloor.predecessor_floor _ _ (fit es conn s j) at_ (lo.trans low) (high.trans hi) prev
  exact ⟨band,loc_,adr,read,prev,floor_.2,width,work⟩

theorem charged : NativeGatePriceIndex.buildComparisons (height es conn s j) table≤
    (2*Accounting.bits C+3*height es conn s j+12)*(1+2*(n/NativeLocalPivots.limit n)) := by
  have size : (NativeGatePriceIndex.finiteRows table).length≤C := (List.length_filterMap_le ..).trans_eq List.length_finRange
  apply (NativeGatePriceIndex.buildComparisons_le _ _ (Accounting.bits C)
    (size.trans (Nat.lt_log2_self (n:=C)).le)).trans
  exact Nat.mul_le_mul_left _ (size.trans (NativeSubatomCorridorNames.count es conn s))

end UndirectedSSSP.NativeSubatomBandGrid
