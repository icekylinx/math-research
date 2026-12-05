import NativeAssignedOuterStock
import NativeMountedExteriorBudget

/-! All reserve cells and finish-interval cells of the actual exterior
catalogue have a linear joint capacity at their native cutoff. A child
slot fee is its original physical fare, inclusive of zero-pocket edges. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
namespace UndirectedSSSP.NativeAssignedExteriorStockLinear
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGroupKeys (Member)
open NativeMountedExteriorBudget (ratio degree)
open NativeAssignedOuterStock (fee arity budget)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (bank : NativeAtomBank.Bank q limit p idx ε)
local notation "rows" => NativeShadowMerge.records q limit
local notation "catalog" => NativeCatalogBoundaries.catalog rows
local notation "cost" => NativeCatalogTours.charge q
local notation "fare" => fun h : Nat => (NativeShadowFinish.price q limit h:ℝ)
local notation "view" => NativeRosterDirectory.build rows
local notation "count" => NativeMemoryGraft.sourceCount q

def rate (ε : ℝ≥0) (a : Member rows) : ℝ :=
  match a.val.tree with
  | .leaf _ => 0
  | .join _ e _ => if 0<e.height then 64/((ε:ℝ)*fare e.height) else 0

def supply (ε : ℝ≥0) (a : Member rows) : ℝ :=
  rate (q:=q) (limit:=limit) ε a*(∑j : Fin (arity q limit a),fee q limit a j)

theorem nonnegative (a : Member rows) : 0≤rate (q:=q) (limit:=limit) ε a := by
  unfold rate
  split
  · exact le_rfl
  · split <;> positivity

theorem local_bound (eps : 0<ε) (a : Member rows) :
    (ε:ℝ)*supply (q:=q) (limit:=limit) ε a≤448*(ratio cost (fare) 0 a.val+ratio cost (fare) 1 a.val)+128*(degree a:ℝ) := by
  cases original : a.val.tree with
  | leaf =>
    simp only [supply,rate,original,zero_mul,mul_zero,ratio,add_zero,zero_add]
    positivity
  | join l e r =>
    by_cases active : 0<e.height
    · let m := NativeExteriorMassRatios.mass cost (l.join e r)
      let w := fare e.height
      let d : ℝ := degree a
      have size := NativeShadowFinish.bound q limit (view) a l r e original
        ⟨0,NativeRosterFinish.size_positive rows (view) a l r e original⟩
      have positive : 0<w := by exact_mod_cast NativeOuterMetric.positive q limit _ size active
      have small : 0<(ε:ℝ) := by exact_mod_cast eps
      have amount := NativeAssignedOuterStock.funded q limit a
      unfold NativeAssignedOuterStock.budget at amount
      rw [NativeCatalogTours.mass,original] at amount
      change (∑j : Fin (arity q limit a),fee q limit a j)≤7*m+2*w*d at amount
      have parity : ratio cost (fare) 0 a.val+ratio cost (fare) 1 a.val=m/w := by
        rcases Nat.mod_two_eq_zero_or_one e.height with eq|eq <;> simp [ratio,original,active,eq,m,w]
      rw [parity]
      change (ε:ℝ)*(rate (q:=q) (limit:=limit) ε a*_ )≤448*(m/w)+128*d
      simp only [rate,original,if_pos active]
      calc
        (ε:ℝ)*(64/((ε:ℝ)*w)*(∑j : Fin (arity q limit a),fee q limit a j)) =
          (64/w)*(∑j : Fin (arity q limit a),fee q limit a j) := by field_simp [small.ne',positive.ne'] <;> ring
        _ ≤ (64/w)*(7*m+2*w*d) := mul_le_mul_of_nonneg_left amount (by positivity)
        _ = _ := by field_simp [positive.ne'];ring
    · simp only [supply,rate,original,if_neg active,zero_mul,mul_zero,ratio,active,false_and,ite_false,add_zero,zero_add]
      positivity

include bank in
theorem total (eps : 0<ε) :
    (ε:ℝ)*((catalog).entries.attach.map (supply (q:=q) (limit:=limit) ε)).sum≤3840*(count:ℝ) := by
  let all := (catalog).entries.attach
  let mass (k : Nat) := fun a : Member rows => ratio cost (fare) k a.val
  let ar := fun a : Member rows => (degree a:ℝ)
  have lift (xs : List (Member rows)) :
      (ε:ℝ)*(xs.map (supply (q:=q) (limit:=limit) ε)).sum≤
      448*((xs.map (mass 0)).sum+(xs.map (mass 1)).sum)+128*(xs.map ar).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have one := local_bound (q:=q) (limit:=limit) eps a
      change (ε:ℝ)*supply (q:=q) (limit:=limit) ε a≤448*(mass 0 a+mass 1 a)+128*ar a at one
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith only [ih,one]
  have ranges (k : Nat) : (all.map (mass k)).sum≤4*(count:ℝ) := by
    simpa only [all,mass,List.attach_map_val] using NativeMountedExteriorBudget.original (bank:=bank) k
  have used := lift all
  have degrees : (all.map ar).sum≤2*(count:ℝ) := NativeMountedExteriorBudget.degree_bound (q:=q) (limit:=limit)
  change (ε:ℝ)*(all.map _).sum≤_
  linarith only [used,degrees,ranges 0,ranges 1]

include bank in
theorem input (eps : 0<ε) :
    (ε:ℝ)*((catalog).entries.attach.map (supply (q:=q) (limit:=limit) ε)).sum≤249600*(q.addresses.size:ℝ) := by
  have bound : NativeMemoryGraft.sourceCount q≤65*q.addresses.size := by
    have bound := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
    unfold NativeMemoryGraft.sourceCount
    omega
  have size : (count:ℝ)≤65*(q.addresses.size:ℝ) := by exact_mod_cast bound
  linarith only [total bank eps,size]

/-- A native physical denominator dominates the exhibited exterior floor.
This is the actual indexed preplacement unit of this specific fork. -/
theorem at_native (C : Nat) (cp : 0<C) (eps : 0<ε) (a : Member rows)
    {l r : NativeRecordLegs.Outer q} {e : NativeGraftCombinedForest.Edge q}
    (raw : a.val.tree=l.join e r) (live : 0<e.height) :
    let w := NativeBufferedScaleSlots.unit (NativeBufferedScaleSlots.slots bank C cp)
      (NativeBufferedWidths.width idx ε) e.height a.val.node
    0<w ∧ 1/w≤rate (q:=q) (limit:=limit) ε a := by
  intro w
  obtain ⟨u,_,read,_,near⟩ := NativeBufferedScaleRead.actual bank eps C cp a raw live
  have fit : NativeBufferedWidths.width idx ε e.height≤2*w := by rw [show w=u from read];exact near.le
  rw [NativeBufferedWidths.width_eq idx ε _ live.ne'] at fit
  have size := NativeShadowFinish.bound q limit (view) a l r e raw
    ⟨0,NativeRosterFinish.size_positive rows (view) a l r e raw⟩
  have pos : 0<fare e.height := by exact_mod_cast NativeOuterMetric.positive q limit _ size live
  have small : 0<(ε:ℝ) := by exact_mod_cast eps
  have wpos : 0<w := by nlinarith only [fit,mul_pos small pos]
  refine ⟨wpos,?_⟩
  simp only [rate,raw,if_pos live]
  apply (div_le_div_iff₀ wpos (mul_pos small pos)).mpr
  nlinarith only [fit]

end UndirectedSSSP.NativeAssignedExteriorStockLinear
