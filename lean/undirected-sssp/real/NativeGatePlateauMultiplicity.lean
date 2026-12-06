import NativeBufferedScaleRead
import NativeShadowFinish

/-! A calibrated exterior plateau contains at most two distinct native
gate levels. The extra slot accounts for the upper guard of a merged
dyadic window, which can coincide with the next window's first slot. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGatePlateauMultiplicity
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGatePriceIndex (octave_growth build_octaves)
open NativeRecordLegs (Outer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "win" => NativeGateIndex.table q limit
local notation "catalogue" => NativeGateCatalog.catalog q limit
local notation "scale" => NativeGateHeight.height q
local notation "fee" => NativeShadowFinish.price q limit

theorem growth (a b : Nat) (live : 0<a) (step : a+2≤b) (bounded : b≤(win).values.size) :
    2*fee a≤fee b := by
  let vals := (NativeGatePriceIndex.build scale catalogue).values
  have bound : b≤vals.length := by simpa [NativeGateIndex.table,NativeGatePriceIndex.materialize,vals] using bounded
  let i := a-1
  have growth := octave_growth (build_octaves scale catalogue (NativeGateHeight.catalog_valid q limit)) i 1
    (by change i+2*1<vals.length;dsimp [i];omega)
  let j : Fin (win).values.size := ⟨i+2,by dsimp [i];omega⟩
  let k : Fin (win).values.size := ⟨b-1,by omega⟩
  have atIdx (u : Fin (win).values.size) : (win).value u.val=vals[u.val]'(by
      have inside := u.isLt;simpa [NativeGateIndex.table,NativeGatePriceIndex.materialize,vals] using inside) := by
    rw [(win).value_at];rfl
  let h : Fin (win).values.size := ⟨a-1,by omega⟩
  have near : 2*(win).value h.val≤(win).value j.val := by
    rw [atIdx,atIdx]
    change 2*vals[i]≤vals[i+2]
    simpa only [Nat.mul_one,pow_one,show 2*vals[i]=vals[i]*2 from mul_comm _ _] using growth
  have later : j≤k := by change i+2≤b-1;dsimp [i];omega
  have asc := (win).ascending j k later
  rw [←(win).value_at j,←(win).value_at k] at asc
  simpa only [NativeShadowFinish.price,ite_eq_right (by omega : a≠0),ite_eq_right (by omega : b≠0)]
    using near.trans asc

variable {q limit} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (bank : NativeAtomBank.Bank q limit p idx ε)
  (C : Nat) (cp : 0<C) (eps : 0<ε)
local notation "rows" => NativeShadowMerge.records q limit
local notation "width" => NativeBufferedWidths.width idx ε
local notation "unitAt" => NativeBufferedScaleSlots.unit (NativeBufferedScaleSlots.slots bank C cp) width

include eps in
theorem calibrated (a b : NativeGroupKeys.Member rows) {L R l r : Outer q} {e f}
    (first : a.val.tree=L.join e R) (last : b.val.tree=l.join f r) (ea : 0<e.height) (fb : 0<f.height)
    (same : unitAt e.height a.val.node=unitAt f.height b.val.node) :
    e.height≤f.height+1 ∧ f.height≤e.height+1 := by
  let idx := NativeRosterDirectory.build rows
  have bounded (x : NativeGroupKeys.Member rows) {l r : Outer q} {z}
      (read : x.val.tree=l.join z r) : z.height≤(win).values.size :=
    Nat.le_of_lt_succ (NativeShadowFinish.bound q limit idx x l r z read
      ⟨0,NativeRosterFinish.size_positive rows idx x l r z read⟩)
  obtain ⟨u,_,ua,au,below⟩ := NativeBufferedScaleRead.actual bank eps C cp a first ea
  obtain ⟨v,_,vb,bv,above⟩ := NativeBufferedScaleRead.actual bank eps C cp b last fb
  have eq := ua.symm.trans (same.trans vb)
  have widthGrowth (x y : Nat) (xp : 0<x) (step : x+2≤y) (valid : y≤(win).values.size) :
      2*width x≤width y := by
    rw [NativeBufferedWidths.width_eq _ _ _ xp.ne',NativeBufferedWidths.width_eq _ _ _ (by omega)]
    have duplicate : 2*(fee x:ℝ)≤(fee y:ℝ) := by exact_mod_cast growth q limit x y xp step valid
    have factor : 0≤(ε:ℝ)/32 := by positivity
    calc 2*((ε:ℝ)/32*(fee x:ℝ)) = (ε:ℝ)/32*(2*(fee x:ℝ)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left duplicate factor
  constructor
  · by_contra! far
    have bound := widthGrowth f.height e.height fb (by omega) (bounded a first)
    linarith only [eq,bv,below,bound]
  · by_contra! far
    have bound := widthGrowth e.height f.height ea (by omega) (bounded b last)
    linarith only [eq,au,above,bound]

end UndirectedSSSP.NativeGatePlateauMultiplicity
