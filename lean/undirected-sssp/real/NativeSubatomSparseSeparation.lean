import NativeSubatomSparseDivergence

/-! An integer LCA returned for two distinct projected copies is the
rank of a genuine divergent positive bridge. A true strict cut name
cannot span that divergence. Hence every sufficiently cheap planning
row routed there strictly increases the true cut's topological key. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseSeparation
open scoped NNReal
open NativeMergeHierarchy (Tree Link Class)
open NativeScaleDivergence (Diverges)
open NativeSubatomIsolatedReplay (priced)
open NativeSubatomStrictReplay (cut)
open NativeSubatomPhysicalForest (Branch Row source)
open NativeSubatomSparseDivergence (combined)
open NativeSubatomMergeEdges (real)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n m : Nat} {I : Type*} {D : Type*}

theorem renamed {t : Tree n I Nat} {x y : Fin n} {e} (d : Diverges x y t e) (f : Link n I Nat→D) :
    Diverges x y (priced f t) ⟨e.tail,e.head,e.id,f e⟩ := by
  have names (u : Tree n I Nat) : (priced f u).leaves=u.leaves := by
    induction u with
    | leaf => rfl
    | join l e r il ir => simp only [priced,Tree.leaves,il,ir]
  induction d with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | across a b => exact .across ((names _).symm ▸ a) ((names _).symm ▸ b)
  | back a b => exact .back ((names _).symm ▸ a) ((names _).symm ▸ b)

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "base" => NativeSubatomPhysicalForest.forest es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "L" => NativeSubatomPositiveProjection.length es conn s j
local notation "stage" => combined K P L none
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "F" => NativeSubatomSparseInput.forest es conn s j
local notation "E" => NativeSubatomSparseInput.rows es conn s j
local notation "at_" => NativeSubatomSparseInput.place es conn s j

theorem bitCut (h : ℝ≥0) (t : Branch es conn s j) (x y : Fin (4*n+n)) :
    (priced (NativeSubatomZeroBuckets.bit (NativeSubatomStrictChildren.mark es conn s j h)) t).Cut (·<1) x y ↔
      (priced H t).Cut (·<h) x y := by
  have names (u : Branch es conn s j) : (priced H u).leaves=u.leaves := by
    induction u with
    | leaf => rfl
    | join l e r il ir => simp only [priced,Tree.leaves,il,ir]
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    simp only [priced,Tree.Cut,il,ir,NativeSubatomStrictChildren.affordable,NativeSubatomZeroBuckets.leaves,names]

theorem physical (h : ℝ≥0) (t : Branch es conn s j) (mem : t∈base) (x y : Fin (4*n)) {e}
    (d : Diverges (real x) (real y) t e) (same : NativeSubatomCutOrder.name es conn s j (cut h) x=NativeSubatomCutOrder.name es conn s j (cut h) y) : H e<h := by
  obtain ⟨u,listed,contains⟩ := NativeSubatomStrictChildren.together es conn s j h x y same
  obtain ⟨u,seen,rfl⟩ := List.mem_map.mp listed
  have clean := (NativeSubatomPhysicalForest.partition es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  have source := (Tree.cut_inside _ _ contains).1
  rw [NativeSubatomZeroBuckets.leaves] at source
  obtain rfl := NativeCutComponents.unique _ clean t u mem seen (real x) (NativeSubatomMeetingCuts.ends d).1 source
  have localCut := (bitCut es conn s j h t _ _).mp contains
  have distinct : (priced H t).leaves.Nodup := by
    have names (z : Branch es conn s j) : (priced H z).leaves=z.leaves := by
      induction z with
      | leaf => rfl
      | join l e r il ir => simp only [priced,Tree.leaves,il,ir]
    rw [names]
    exact (List.nodup_flatMap.mp clean).1 _ mem
  exact (NativeSubatomMeetingCuts.divergence (renamed d H) (NativeSubatomPricedForest.ordered es conn s j t mem) distinct (·<h) (fun a b => a.trans_lt b)).mp localCut

theorem landing (x y : Fin (4*n)) (apart : at_ x≠at_ y) {k : Nat}
    (found : NativeIntegerRouting.locate E (at_ x) (at_ y)=some k) :
    ∃t∈base,∃e,Diverges (at_ x) (at_ y) (stage t) e ∧ e.height.val=k := by
  let X := at_ x
  let Y := at_ y
  have meeting := NativeIntegerRouting.meeting E X Y apart k found
  have exact_ := NativeSubatomMeetingCuts.replay F (NativeSubatomSparseInput.joined es conn s j) (NativeSubatomSparseInput.ordered es conn s j) (NativeSubatomSparseInput.names es conn s j)
  obtain ⟨v,inside,closed⟩ := (exact_ (k+1) X Y).mp meeting.2
  have endpoints := Tree.cut_inside _ _ closed
  obtain ⟨e,d⟩ := NativeScaleDivergence.exists_divergence v endpoints.1 endpoints.2 apart
  have distinct := (NativeSubatomSparseInput.names es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  have upper := (NativeSubatomMeetingCuts.divergence d (NativeSubatomSparseInput.ordered es conn s j v inside) ((List.nodup_flatMap.mp distinct).1 v inside)
    (fun w => w.val<k+1) (fun a b => Nat.lt_of_le_of_lt a b)).mp closed
  have lower : k≤e.height.val := le_of_not_gt (fun low => meeting.1 ((exact_ k X Y).mpr ⟨v,inside,d.cut (fun w => w.val<k) low⟩))
  rw [NativeSubatomSparseDivergence.forest] at inside
  obtain ⟨t,inT,rfl⟩ := List.mem_map.mp inside
  exact ⟨t,inT,e,d,by omega⟩

theorem separates (x y : Fin (4*n)) (apart : at_ x≠at_ y) (i : Fin B)
    (found : NativeIntegerRouting.locate E (at_ x) (at_ y)=some i.val) :
    NativeSubatomCutOrder.name es conn s j (cut (P i)) x≠NativeSubatomCutOrder.name es conn s j (cut (P i)) y := by
  obtain ⟨t,inside,e,d,k⟩ := landing es conn s j x y apart found
  obtain ⟨a,atA,_,same⟩ := NativeSubatomSparseDivergence.actual es conn s j t inside (real x) (real y) e d
  intro eq
  have less := physical es conn s j (P i) t inside x y atA eq
  exact less.ne (same.symm.trans (congrArg P (Fin.ext k)))

end UndirectedSSSP.NativeSubatomSparseSeparation
