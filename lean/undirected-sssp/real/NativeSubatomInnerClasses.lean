import NativeSubatomGateFence

/-! For every classified internal row, keep the actual predecessor for
its own numerical price. Thus a sub-base aligned edge and a gate use
one and the same global cut convention. The bounds at the boundary of
private and shared work apply at both physical endpoints. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomInnerClasses
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block owner base)
open NativeSubatomTreeRows (Ord)
open NativeSubatomRoundedInner (Code)
open NativeSubatomMeshCut (cuts locate)
open NativeSubatomGateFence (limit)
open ReferenceGateWindows (Windows GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "B" => Block es conn s j
local notation "G" => NativeSubatomTinyParts.graph es conn s j
local notation "cls" => NativeSubatomBlockWindows.modes es conn s j
local notation "g" => NativeSubatomBandGrid.grid es conn s j
local notation "priv" => NativeSubatomLocalGrid.grids es conn s j
local notation "cut" => cuts es conn s j
local notation "H" => NativeSubatomBlockWindows.maxima es conn s j
local notation "codes" => NativeSubatomRoundedInner.run es conn s j

theorem lower {k : Nat} (grid : Windows k) {i : Nat} {a b : ℝ≥0} (hit : GlobalPred grid i b)
    (lo : grid.value i≤a) (hi : a≤b) : GlobalPred grid i a :=
  ⟨hit.1,lo,hi.trans_lt hit.2.2.1,fun j small => hit.2.2.2 j (small.trans hi)⟩

theorem single {input : Vector (Option (NativeGatePriceIndex.Family ℝ≥0)) 1} (fuel : Nat)
    (valid : NativeGatePriceIndex.ValidInput fuel input) (z h : ℝ≥0) (at_ : input.get 0=some ⟨z,h⟩) :
    let table := NativeGatePriceIndex.materialize fuel input valid
    ∃i : Fin table.values.size,table.value i=z := by
  let row : NativeGatePriceIndex.Named ℝ≥0 1 := ⟨0,⟨z,h⟩⟩
  have named : NativeGatePriceIndex.finiteRows input=[row] := by
    simp only [NativeGatePriceIndex.finiteRows,show List.finRange 1=[0] from rfl,List.filterMap_cons,List.filterMap_nil,at_,Option.map_some]
    rfl
  have sorted := (NativeGatePriceIndex.sort_perm NativeGatePriceIndex.Family.low (NativeGatePriceIndex.finiteRows input)).trans (List.Perm.of_eq named)
  have grouped : NativeGatePriceIndex.coalesce [row]=[⟨z,h,[row]⟩] := rfl
  have contains : z∈(NativeGatePriceIndex.build fuel input).values := by
    change z∈NativeGatePriceIndex.prices fuel (NativeGatePriceIndex.coalesce _)
    rw [List.perm_singleton.mp sorted,grouped]
    simp only [NativeGatePriceIndex.prices,List.flatMap_cons,List.flatMap_nil,List.append_nil,NativeGatePriceIndex.bandPrices]
    rw [NativeGatePriceIndex.doubling]
    split <;> simp
  obtain ⟨k,eq⟩ := List.mem_iff_get.mp contains
  let table := NativeGatePriceIndex.materialize fuel input valid
  let i : Fin table.values.size := ⟨k.val,by simpa only [table,NativeGatePriceIndex.materialize,List.size_toArray] using k.isLt⟩
  exact ⟨i,(table.value_at i).trans (by simpa only [table,NativeGatePriceIndex.materialize,List.getElem_toArray,i,List.get_eq_getElem] using eq)⟩

def Right (k : Ord es conn s j) : Code (Block es conn s j)→Prop :=
  let e := (G).get k
  let c := owner es conn s j e.left
  let w := e.weight
  fun code => match code with
  | .zero => w=0 ∧ (cls).get c=.zero
  | .exact => w<(cut).get c ∧ w≤limit es conn s j c
  | .localBand b i => b=c ∧ (cls).get c=.isolated ∧ GlobalPred ((priv).get c) i w ∧ (cut).get c≤((priv).get c).value i
  | .globalBand i => (∃a,(cls).get c=.aligned a) ∧ GlobalPred g i w ∧ limit es conn s j c≤(g).value i

theorem exact (k : Ord es conn s j) : Right es conn s j k ((codes).get k).1 := by
  let w := ((G).get k).weight
  let c := owner es conn s j ((G).get k).left
  let z := (base es conn s j).get c
  let t := (cut).get c
  let M := (H).get c
  have high : w≤M := NativeSubatomRoundedInner.bound es conn s j k
  have rd := NativeSubatomRoundedInner.read es conn s j k
  change (codes).get k=NativeSubatomRoundedInner.encode g ((priv).get c) c ((cls).get c) t z w at rd
  rw [rd]
  by_cases cheap : w<t
  · simp only [NativeSubatomRoundedInner.encode,ite_eq_left cheap]
    change w<t ∧ w≤limit es conn s j c
    refine ⟨cheap,?_⟩
    cases tag : (cls).get c with
    | zero =>
      have empty := (NativeSubatomBlockWindows.zero es conn s j c tag).2
      unfold limit;rw [tag];exact high.trans_eq empty
    | isolated => unfold limit;rw [tag];exact high
    | aligned _ => unfold limit;rw [tag];exact cheap.le
  · simp only [NativeSubatomRoundedInner.encode,ite_eq_right cheap]
    cases tag : (cls).get c with
    | zero =>
      change w=0 ∧ (cls).get c=.zero
      exact ⟨nonpos_iff_eq_zero.mp (high.trans_eq (NativeSubatomBlockWindows.zero es conn s j c tag).2),tag⟩
    | isolated =>
      have same : t=z := NativeSubatomMeshCut.independent es conn s j c (.inr tag)
      have zw : z≤w := same ▸ le_of_not_gt cheap
      obtain ⟨band,r,_,found,pred,_,_,_⟩ := NativeSubatomLocalGrid.locate es conn s j c tag w zw (high.trans (le_max_right ..))
      simp only [found,Option.elim_some]
      change c=c ∧ (cls).get c=.isolated ∧ GlobalPred ((priv).get c) r.index w ∧ t≤((priv).get c).value r.index
      refine ⟨rfl,tag,pred,?_⟩
      obtain ⟨_,atZ,_,_,bottom,_,_,_⟩ := NativeSubatomLocalGrid.locate es conn s j c tag z le_rfl (le_max_left ..)
      have req : ((NativeSubatomLocalGrid.requests es conn s j).get c).get 0=some ⟨z,max z M⟩ := by
        rw [NativeSubatomLocalGrid.get,tag];exact ite_eq_right (NativeSubatomLocalGrid.isolated es conn s j c tag).ne'
      have src : (priv).get c=NativeGatePriceIndex.materialize _ _ (NativeSubatomLocalGrid.fit es conn s j c) := Vector.getElem_ofFn c.isLt
      have foundBase : ∃i : Fin ((priv).get c).values.size,((priv).get c).value i=z := by
        rw [src];exact single _ _ z _ req
      obtain ⟨i,hit⟩ := foundBase
      have le := bottom.2.2.2 i hit.le
      have ins : atZ.index<((priv).get c).values.size := by have h := bottom.1;omega
      have order := ((priv).get c).ascending i ⟨atZ.index,ins⟩ le
      rw [←((priv).get c).value_at i,←((priv).get c).value_at ⟨atZ.index,ins⟩,hit] at order
      exact same.trans_le (order.trans ((NativeSubatomGateFence.mono _ zw bottom pred).2))
    | aligned a =>
      obtain ⟨_,r,_,found,pred,_,_,_⟩ := NativeSubatomBandGrid.locate es conn s j _ (NativeSubatomMeshCut.registered es conn s j c a tag)
        (max z w) (le_max_left ..) (max_le_max_left _ high)
      change locate g a (max z w)=some r at found
      change Right es conn s j k (((locate g a (max z w)).elim (.zero,2) (fun r => (.globalBand r.index,2+r.comparisons))).1)
      rw [found]
      change (∃a,(cls).get c=.aligned a) ∧ GlobalPred g r.index w ∧ limit es conn s j c≤(g).value r.index
      obtain ⟨r0,rd0,cut0,basePred,_⟩ := NativeSubatomMeshCut.aligned es conn s j c a tag
      have floor_ : t≤(g).value r.index := cut0.trans_le ((NativeSubatomGateFence.mono g (le_max_left z w) basePred pred).2)
      refine ⟨⟨a,tag⟩,?_,by simpa only [limit,tag] using floor_⟩
      by_cases small : w≤z
      · rw [max_eq_left small] at found pred
        have equal : r=r0 := Option.some.inj (found.symm.trans rd0)
        subst r0
        apply lower g pred _ small
        exact cut0.symm.trans_le (le_of_not_gt cheap)
      · simpa only [max_eq_right (le_of_not_ge small)] using pred

end UndirectedSSSP.NativeSubatomInnerClasses
