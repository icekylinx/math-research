import NativeAssignedOuterGaps
import NativePhysicalOuterOffers

/-! Catalogue ownership and capacity of the individual exterior entries
debited by an exterior fare on the physical forest. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 350000
namespace UndirectedSSSP.NativeAssignedOuterStock
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree Link)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "idx" => NativeRosterDirectory.build rows
variable (g : Member (NativeShadowMerge.records q limit))
local notation "c" => ((idx).data.get (address rows g)).size
local notation "cert" => (NativeCatalogTours.localData q limit g).cert
local notation "price" => NativeShadowFinish.price q limit

abbrev arity := (c-1+1)+(c-1)

def fee : Fin (arity q limit g) → ℝ :=
  match h : g.val.tree with
  | .leaf _ => fun _ => 0
  | .join l e r => NativeAssignedOuterGaps.fees (NativeShadowFinish.build q limit idx g l r e h)

def allowance {N : Nat} {I : Type*} (mass : ℝ) (size : Nat) (unit : Nat→ℝ≥0) :
    Tree N I Nat → ℝ
  | .leaf _ => 0
  | .join _ e _ => 7*mass+2*(unit e.height:ℝ)*size

def budget := allowance (cert).mass c price g.val.tree

private theorem read {l e r} (h : g.val.tree=.join l e r) :
    fee q limit g=NativeAssignedOuterGaps.fees (NativeShadowFinish.build q limit idx g l r e h) := by
  unfold fee
  split
  · rename_i eq
    rw [h] at eq
    contradiction
  · rename_i _ _ _ eq
    cases h.symm.trans eq
    rfl

private theorem leaf {x} (h : g.val.tree=.leaf x) : fee q limit g=fun _ => 0 := by
  unfold fee
  split
  · rfl
  · rename_i _ _ _ eq
    rw [h] at eq
    contradiction

theorem positive (i : Fin (arity q limit g)) : 0≤fee q limit g i := by
  cases h : g.val.tree with
  | leaf x => rw [leaf q limit g h]
  | join l e r =>
    rw [read q limit g h]
    exact NativeAssignedOuterGaps.positive _ _

theorem funded : (∑ i : Fin (arity q limit g),fee q limit g i)≤budget q limit g := by
  cases h : g.val.tree with
  | leaf x =>
    rw [leaf q limit g h]
    simp only [Finset.sum_const_zero]
    exact (congrArg (allowance (cert).mass c price) h).symm.le
  | join l e r =>
    rw [read q limit g h]
    let layout := NativeRosterFinish.directory rows idx g l r e h
    let res := NativeShadowFinish.reserve q limit idx g l r e h
    have separate := NativeRosterFinish.budgets rows idx g l r e h cert _ (NativeCatalogTours.localData q limit g).priced
    change (∑i,4*res i)≤4*(cert).mass at separate
    rw [←Finset.mul_sum] at separate
    apply le_trans _ (congrArg (allowance (cert).mass c price) h).symm.le
    exact NativeAssignedOuterGaps.once _ (fun i => ((layout.children i).certificate cert).mass_nonnegative)
      (by linarith only [separate])

variable (r : NativePhysicalOuterOffers.Receipt q limit (NativeRosterDirectory.build (NativeShadowMerge.records q limit)))

def debit : List (NativeAssignedWeightedSlots.Slot (arity q limit)) :=
  (NativeAssignedOuterGaps.issued r.lo r.hi).map (fun k => ⟨r.parent,k⟩)

theorem priced : ((debit q limit r).map (fun s => fee q limit s.1 s.2)).sum=(r.fee idx:ℝ) := by
  unfold debit
  rw [List.map_map]
  change ((NativeAssignedOuterGaps.issued r.lo r.hi).map (fee q limit r.parent)).sum=_
  rw [read q limit r.parent r.fork]
  unfold NativePhysicalOuterOffers.Receipt.fee NativeGraftMixedBoundaries.fare
  rw [←NativeAssignedOuterGaps.priced _ r.lo r.hi r.increasing.le,Real.coe_toNNReal]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact NativeAssignedOuterGaps.positive _ _

end UndirectedSSSP.NativeAssignedOuterStock
