import NativePreplacementHostBills
import NativeAssignedSourceLoad
import NativeGraftNormalizedSource

/-! A single occurrence index for every host issued by the original combined
source forest. Its rates have the same sum as the concatenated native tapes. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeAssignedHostStock
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftInnerSources (Shape)
open NativePreplacementClocks (Host hosts ratio weight)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit p idx ε) (C : Nat) (cp : 0<C)
local notation "state" => NativeGraftCombinedRoster.state b
local notation "roots" => NativeMergeHierarchy.forest state
abbrev Entry (q0 : mask.Quotient) := (t : Shape q0) × Host t

def table : List (Entry q) := (roots).flatMap fun t => (hosts C cp t).map (Sigma.mk t)
abbrev Slot := Fin (table b C cp).length
def item (j : Slot b C cp) := (table b C cp).get j
def price (j : Slot b C cp) := ratio (item b C cp j).2

theorem stored {t : Shape q} (r : Fin (NativeGraftCombinedNames.Count q)) (atR : (state).trees.get r=some t)
    (h : Host t) (stock : h∈hosts C cp t) : ∃j : Slot b C cp,item b C cp j=⟨t,h⟩ := by
  have present : (⟨t,h⟩ : Entry q)∈table b C cp :=
    List.mem_flatMap.mpr ⟨t,(NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,atR⟩,List.mem_map_of_mem stock⟩
  exact List.mem_iff_get.mp present

theorem positive (eps : 0<ε) (j : Slot b C cp) : 0≤price b C cp j := by
  let entry := item b C cp j
  have occurs : entry∈table b C cp := List.get_mem ..
  obtain ⟨t,real,h⟩ := List.mem_flatMap.mp occurs
  obtain ⟨k,on,same⟩ := List.mem_map.mp h
  change 0≤ratio entry.2
  rw [←same]
  obtain ⟨r,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp real
  have positive := NativePreplacementClocks.positive C cp t (NativeGraftSourceHierarchy.actual b eps stored) k on
  exact div_nonneg (List.sum_nonneg (fun x hx => by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx;exact e.id.coe_nonneg)) positive.le

private theorem array {A : Type*} (xs : List A) : (List.finRange xs.length).map xs.get=xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem total (eps : 0<ε) : (∑j : Slot b C cp,price b C cp j)≤NativeGraftNormalizedSource.total b C cp := by
  rw [←List.toFinset_finRange (table b C cp).length,List.sum_toFinset _ (List.nodup_finRange _)]
  let fee := fun h : Entry q => ratio h.2
  have eq : ((List.finRange (table b C cp).length).map (price b C cp)).sum=((table b C cp).map fee).sum := by
    calc
      _ = (((List.finRange (table b C cp).length).map (table b C cp).get).map fee).sum := by rw [List.map_map]; rfl
      _ = _ := congrArg (fun xs => (xs.map fee).sum) (array _)
  rw [eq]
  have each (t : Shape q) (seen : t∈roots) :
      ((hosts C cp t).map ratio).sum≤NativeGraftNormalizedSource.bill C cp t := by
    obtain ⟨r,registered⟩ := (NativeMergeHierarchy.mem_forest _ _).mp seen
    apply NativePreplacementClocks.budget C cp t (NativeGraftSourceHierarchy.actual b eps registered)
    intro e inside height
    obtain ⟨nonneg,cost⟩ := NativeGraftCombinedMetric.priced b eps registered inside
    rw [le_antisymm height nonneg,mul_zero] at cost
    exact le_antisymm cost e.id.coe_nonneg
  have all (ts : List (Shape q)) (sub : ts⊆roots) :
      ((ts.flatMap fun t => (hosts C cp t).map (Sigma.mk t)).map fee).sum≤
        (ts.map (NativeGraftNormalizedSource.bill C cp)).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_map]
      exact add_le_add (each t (sub List.mem_cons_self)) (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  exact all roots (fun _ h => h)

end UndirectedSSSP.NativeAssignedHostStock
