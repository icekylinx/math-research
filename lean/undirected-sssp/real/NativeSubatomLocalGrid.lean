import NativeSubatomMeshCut

/-! A component whose internal mesh ends before its earliest attachment
gets its own short dyadic table. The table starts at the attained
radius and stops at the actual maximum internal edge, using at most
four times the distortion exponent as fuel. No cross-component
comparison of these private price ranges is performed. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomLocalGrid
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block base)
open NativeSubatomBlockWindows (Mode maxima)
open NativeGatePriceIndex (Family ValidInput)
open ReferenceGateWindows (GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "B" => Block es conn s j
local notation "tags" => NativeSubatomBlockWork.evaluate es conn s j
local notation "minR" => base es conn s j
local notation "maxE" => maxima es conn s j

def span := 4*(NativeSubatomProgram.q es conn s j).exponent

def request {k : Nat} (mode : Mode k) (z h : ℝ≥0) : Option (Family ℝ≥0) :=
  match mode with
  | .isolated => if z=0 then none else some ⟨z,max z h⟩
  | _ => none

def requests :=
  let cls := tags
  let lowest := minR
  let highest := maxE
  Vector.ofFn (fun c : B => Vector.replicate 1 (request (cls.get c).1 (lowest.get c) (highest.get c)))

theorem get (c : B) (i : Fin 1) : ((requests es conn s j).get c).get i=
     request ((NativeSubatomBlockWindows.modes es conn s j).get c) ((minR).get c) ((maxE).get c) := by
  rw [requests,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt,show (Vector.replicate 1 _).get i=_ from Vector.getElem_replicate i.isLt,
    (NativeSubatomBlockWork.read es conn s j c).1]

theorem fit (c : B) : ValidInput (span es conn s j) ((requests es conn s j).get c) := by
  intro i w seen
  rw [get] at seen
  cases tag : (NativeSubatomBlockWindows.modes es conn s j).get c with
  | zero => simp [request,tag] at seen
  | aligned k => simp [request,tag] at seen
  | isolated =>
    by_cases z : (minR).get c=0
    · simp [request,tag,z] at seen
    · simp only [request,tag,ite_eq_right z,Option.some.injEq] at seen
      subst w
      refine ⟨bot_lt_iff_ne_bot.mpr z,le_max_left _ _,max_le ?_ ?_⟩
      · exact le_mul_of_one_le_right zero_le (one_le_pow₀ (by norm_num))
      · have top := NativeSubatomBlockWindows.upper es conn s j c
        apply top.trans_eq
        rw [mul_comm,NativeSubatomMacroSpread.factor,←pow_mul,span,Nat.mul_comm (NativeSubatomProgram.q es conn s j).exponent 4]

def grids :=
  let req := requests es conn s j
  let bound := span es conn s j
  Vector.ofFn (fun c : B => NativeGatePriceIndex.materialize bound (req.get c) (fit es conn s j c))

theorem isolated (c : B) (tag : (NativeSubatomBlockWindows.modes es conn s j).get c=.isolated) :
    0<(minR).get c := by
  by_contra! neg
  have zero := neg.antisymm zero_le
  rw [NativeSubatomBlockWindows.modes,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt] at tag
  simp [zero] at tag

theorem locate (c : B) (tag : (NativeSubatomBlockWindows.modes es conn s j).get c=.isolated) (p : ℝ≥0)
    (lower : (minR).get c≤p) (upper : p≤max ((minR).get c) ((maxE).get c)) :
    let g := (grids es conn s j).get c
    ∃ band r,g.windows.get 0=some band ∧ NativeSubatomMeshCut.locate g 0 p=some r ∧
      GlobalPred g r.index p ∧ p<2*g.value r.index ∧
      band.high.val-band.low.val≤2*span es conn s j+1 ∧
      r.comparisons≤DyadicTable.bits (band.high.val-band.low.val)+2 := by
  have seen : ((requests es conn s j).get c).get 0=some ⟨(minR).get c,max ((minR).get c) ((maxE).get c)⟩ := by
    rw [get,tag];exact ite_eq_right (isolated es conn s j c tag).ne'
  rw [grids,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt]
  obtain ⟨band,r,addr,yes,pred,width,cost⟩ := NativeGatePriceIndex.named_predecessor _ _ (fit es conn s j c) seen
    (toLex (p,0)) rfl lower upper
  have half := (NativeGateFloor.predecessor_floor _ _ (fit es conn s j c) seen lower upper pred).2
  exact ⟨band,r,addr,yes,pred,half,width,cost⟩

theorem charged : (∑ c : B,NativeGatePriceIndex.buildComparisons (span es conn s j) ((requests es conn s j).get c))≤
    4*n*(3*span es conn s j+12) := by
  have per (c : B) : NativeGatePriceIndex.buildComparisons (span es conn s j) ((requests es conn s j).get c)≤3*span es conn s j+12 := by
    have size : (NativeGatePriceIndex.finiteRows ((requests es conn s j).get c)).length≤1 :=
      (List.length_filterMap_le ..).trans_eq List.length_finRange
    simpa only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] using
      (NativeGatePriceIndex.buildComparisons_le (span es conn s j) _ 0 (by simpa only [pow_zero] using size)).trans (Nat.mul_le_mul_left _ size)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun c _ => per c)).trans
    (by simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using Nat.mul_le_mul_right (3*span es conn s j+12) (NativeSubatomBlockWork.pieces es conn s j))

end UndirectedSSSP.NativeSubatomLocalGrid
