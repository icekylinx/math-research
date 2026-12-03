import MarkVolumes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The linear bound counts each actual nonempty (comparison component,
local octave) box once. Strict atoms do not add any boxes. Its chosen
maximum-U witness yields one charge per distinct tail in that box. -/
namespace UndirectedSSSP.BoxVolume
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W)
open UndirectedSSSP.NearGraph
open UndirectedSSSP.MarkOctaves (origin exponent)
open UndirectedSSSP.NearCalendar (comparison)
open scoped BigOperators
noncomputable section

private theorem finite_geometric (a w : W) (pos : 0<a) (indices : Finset Nat)
    (active : ∀ i ∈ indices, w ≤ 2*(a*2^i)) : ∑ i ∈ indices, w/(a*2^i) ≤ 4 := by
  let xs := indices.toList
  let sorted := xs.mergeSort (fun i j => decide (i≤j))
  have perm : sorted.Perm xs := List.mergeSort_perm _ _
  have weak : sorted.Pairwise (·≤·) := by
    have h := List.pairwise_mergeSort (le := fun i j : Nat => decide (i≤j))
      (fun _ _ _ l r => decide_eq_true ((of_decide_eq_true l).trans (of_decide_eq_true r)))
      (fun i j => by simp [le_total]) xs
    simpa [sorted] using h
  have nd : sorted.Nodup := perm.nodup_iff.mpr indices.nodup_toList
  have ac : ∀ i ∈ sorted, w ≤ 2*(a*2^i) := fun i mem => active i (Finset.mem_toList.mp (perm.mem_iff.mp mem))
  have bound := MarkVolumes.single_edge a w pos sorted ((weak.and nd).imp (fun h => lt_of_le_of_ne h.1 h.2)) ac
  have eq := (perm.map (fun i => w/(a*2^i))).sum_eq
  rw [eq] at bound
  simpa [xs] using bound

/-- A fixed original vertex pays at most four over all boxes. The Finset key
itself prevents two boxes at the same component/octave. Individual atom
identities and their number are absent from this indexing. -/
theorem tail_budget {C V : Type*} [DecidableEq C] [DecidableEq V]
    (bs : Finset (C × Nat)) (paid : C × Nat → Finset V) (owner : V → C) (orig : C → W) (lev : V → W)
    (local_pay : ∀ b ∈ bs, ∀ v ∈ paid b, b.1 = owner v ∧ 0<orig b.1 ∧ lev v ≤ 2*(orig b.1*2^b.2))
    (v : V) : ∑ b ∈ bs, (if v∈paid b then lev v/(orig b.1*2^b.2) else 0) ≤ 4 := by
  classical
  let selected := bs.filter (fun b => v ∈ paid b)
  by_cases empty : selected = ∅
  · rw [←Finset.sum_filter]; simpa [selected] using congrArg (fun S : Finset (C × Nat) => ∑ b ∈ S, lev v/(orig b.1*2^b.2)) empty |>.le.trans (by simp)
  · obtain ⟨one,listed⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have facts : ∀ b ∈ selected, b.1=owner v ∧ 0<orig b.1 ∧ lev v ≤ 2*(orig b.1*2^b.2) := by
      intro b hb
      obtain ⟨present,uses⟩ := Finset.mem_filter.mp hb
      exact local_pay b present v uses
    have first := facts one listed
    have pos : 0<orig (owner v) := first.1 ▸ first.2.1
    let ids := selected.image Prod.snd
    have bound := finite_geometric (orig (owner v)) (lev v) pos ids (by
      intro i hi
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
      simpa [(facts b hb).1] using (facts b hb).2.2)
    have inject : ∀ a ∈ selected, ∀ b ∈ selected, a.2=b.2 → a=b :=
      fun a ha b hb same => Prod.ext ((facts a ha).1.trans (facts b hb).1.symm) same
    change (∑ i ∈ selected.image Prod.snd, _) ≤ _ at bound
    rw [Finset.sum_image (fun a ha b hb same => inject a ha b hb same)] at bound
    rw [←Finset.sum_filter]
    apply le_trans (b := ∑ b ∈ selected, lev v/(orig (owner v)*2^b.2)) _ bound
    apply le_of_eq (Finset.sum_congr rfl (fun b hb => ?_))
    rw [(facts b hb).1]

private def positiveSites {g : MarkTree.Tree W} := Finset.univ.filter (fun v : V g => 0 < level g v)

def key {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (v : V g) := (comparison es k v,exponent es k v)

def boxes {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) := (@positiveSites g).image (key es k)

def inside {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (b : V g × Nat) :=
  (@positiveSites g).filter (fun v => key es k v = b)

theorem box_count {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) : (boxes es k).card ≤ vertices g :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

private theorem occupied {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} {b : V g × Nat} (hb : b ∈ boxes es k) :
    (inside es k b).Nonempty := by
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hb
  exact ⟨v,Finset.mem_filter.mpr ⟨hv,eq⟩⟩

def edgeOf {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (b : V g × Nat) := origin es k b.1 * 2^b.2

/-- Eagerly written per-box maximum U. It is a true maximum of all sites
from all strict atoms in the box. The empty value is never scheduled. -/
def horizon {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (b : V g × Nat) :=
  (inside es k b).sup (upper g)

private theorem witness {g : MarkTree.Tree W} {es : List (E g)} {k : Nat} {b : V g × Nat} (hb : b ∈ boxes es k) :
    ∃ v, key es k v=b ∧ 0<level g v ∧ upper g v = horizon es k b ∧
      MarkOctaves.base es k v = edgeOf es k b ∧ 0<origin es k b.1 := by
  obtain ⟨v,hv,largest⟩ := Finset.exists_max_image (inside es k b) (upper g) (occupied hb)
  obtain ⟨positive,eq⟩ := Finset.mem_filter.mp hv
  have pos := (Finset.mem_filter.mp positive).2
  obtain ⟨originPos,h⟩ := MarkOctaves.positive_exponent es k v pos
  refine ⟨v,eq,pos,le_antisymm (Finset.le_sup hv) (Finset.sup_le largest),?_,?_⟩
  · exact eq ▸ h
  · exact eq ▸ originPos

/-- Exactly the slots written for one occupied merged box, inclusive of
its first deadline. -/
def slots {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) (b : V g × Nat) :=
  NearCalendar.lastIndex (edgeOf es k b) (horizon es k b) k+1

private theorem numeric_slots {H U S : W} {i : Nat} (pos : 0<H)
    (last : FrameSchedule.timeAt H (NearCalendar.width H) i ≤ U+H/4) (paid : U ≤ S+H/4) :
    (i+1:Nat) ≤ (3:W) + 4*(S/H) := by
  rw [NearCalendar.time_formula] at last
  change (((H+(i:W)*(H/4):W):ℝ)) ≤ (((U+H/4:W):ℝ)) at last
  change (U:ℝ) ≤ ((S+H/4:W):ℝ) at paid
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_ofNat] at last paid
  have Hp : (0:ℝ)<H := pos
  change ((((i+1:Nat):W):ℝ)) ≤ ((3+4*(S/H):W):ℝ)
  push_cast
  field_simp
  linarith only [last,paid,Hp]

/-- There is one set of distinct original-vertex tails for each merged box.
It covers all its actual written deadlines, even if many strict atoms share
that same component and octave. -/
theorem one_box {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hm : ∃ q : Site g, mark q) {k : Nat} (pk : 0<k) (small : NearestMarks.BranchesSmall g k)
    {b : V g × Nat} (hb : b∈boxes es k) :
    ∃ paid : Finset (V g), (slots es k b:W) ≤ 3+4*(∑ v ∈ paid, level g v/edgeOf es k b) ∧
      ∀ v ∈ paid, b.1=comparison es k v ∧ 0<origin es k b.1 ∧ level g v ≤ 2*edgeOf es k b := by
  classical
  obtain ⟨x,keyX,_,upperX,baseX,orgPos⟩ := witness hb
  have br := MarkOctaves.actual_brackets es k x
  rw [baseX] at br
  obtain ⟨legs,nd,cost,edge⟩ := MarkVolumes.prefix_for_vertex mst hm pk small x _ br.2
  let paid := (legs.map MarkVolumes.Leg.u).toFinset
  have sumPrice : MarkVolumes.cost legs ≤ ∑ v ∈ paid, level g v := by
    rw [show (∑ v ∈ paid, level g v) = ((legs.map MarkVolumes.Leg.u).map (level g)).sum from List.sum_toFinset (level g) nd,List.map_map]
    exact List.sum_le_sum (fun e he => (edge e he).2.2.1)
  have covers := (NearCalendar.count_spec br.1 br.2 (levels hm small x).1 (levels hm small x).2).2
  rw [upperX] at covers cost
  have Hp : 0<edgeOf es k b := mul_pos orgPos (pow_pos (by norm_num) _)
  refine ⟨paid,?_,?_⟩
  · simp only [div_eq_mul_inv,←Finset.sum_mul]
    rw [←div_eq_mul_inv]
    exact numeric_slots Hp covers (cost.trans (add_le_add sumPrice (le_refl _)))
  · intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact ⟨(congrArg Prod.fst keyX).symm.trans (edge e he).2.1.symm,orgPos,(edge e he).2.2.2⟩

def positiveSlots {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) := ∑ b ∈ boxes es k, slots es k b

theorem actual_linear_volume {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hm : ∃ q : Site g, mark q) {k : Nat} (pk : 0<k) (small : NearestMarks.BranchesSmall g k) :
    positiveSlots es k ≤ 19*vertices g := by
  classical
  let bs := boxes es k
  let paid : V g × Nat → Finset (V g) := fun b => if hb : b ∈ bs then (one_box mst hm pk small hb).choose else ∅
  have localCost (b) (hb : b∈bs) : (slots es k b:W) ≤ 3+4*(∑ v ∈ paid b, level g v/edgeOf es k b) := by
    simpa only [paid,dif_pos hb] using (one_box mst hm pk small hb).choose_spec.1
  have localPay : ∀ b∈bs, ∀ v∈paid b, b.1=comparison es k v ∧ 0<origin es k b.1 ∧ level g v≤2*edgeOf es k b := by
    intro b hb
    simpa only [paid,dif_pos hb] using (one_box mst hm pk small hb).choose_spec.2
  let q := fun (b : V g × Nat) (v : V g) => if v∈paid b then level g v/edgeOf es k b else 0
  have spread (b : V g × Nat) : (∑ v, q b v) = ∑ v ∈ paid b, level g v/edgeOf es k b := by
    simp [q,←Finset.sum_filter]
  have tails (v : V g) : (∑ b ∈ bs, q b v) ≤ 4 := tail_budget bs paid (comparison es k) (origin es k) (level g) localPay v
  have allCharges : (∑ b ∈ bs, ∑ v, q b v) ≤ 4*(vertices g:W) := by
    rw [Finset.sum_comm]
    calc (∑ v, ∑ b ∈ bs, q b v) ≤ ∑ _v : V g, (4:W) := Finset.sum_le_sum (fun v _ => tails v)
         _ = _ := by simp [V,nsmul_eq_mul,mul_comm]
  have B : (bs.card:W) ≤ (vertices g:W) := by exact_mod_cast box_count es k
  have objective : (∑ b ∈ bs, (slots es k b:W)) ≤ 19*(vertices g:W) := by
    calc (∑ b ∈ bs, (slots es k b:W)) ≤ ∑ b ∈ bs, (3+4*(∑ v, q b v)) :=
           Finset.sum_le_sum (fun b hb => by rw [spread]; exact localCost b hb)
         _ = 3*(bs.card:W)+4*(∑ b ∈ bs, ∑ v, q b v) := by
           rw [Finset.sum_add_distrib,Finset.sum_const,Finset.mul_sum]; simp [nsmul_eq_mul,mul_comm]
         _ ≤ 3*(vertices g:W)+4*(4*(vertices g:W)) :=
           add_le_add (mul_le_mul_of_nonneg_left B (by norm_num)) (mul_le_mul_of_nonneg_left allCharges (by norm_num))
         _ = _ := by ring
  exact_mod_cast objective

/-- Zero sites contribute at most one zero singleton deadline per
comparison component, irrespective of their strict atoms. -/
def zeroBoxes {g : MarkTree.Tree W} (es : List (E g)) (k : Nat) :=
  (Finset.univ.filter (fun x : V g => level g x=0)).image (comparison es k)

theorem all_box_deadlines {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hm : ∃ q : Site g, mark q) {k : Nat} (pk : 0<k) (small : NearestMarks.BranchesSmall g k) :
    positiveSlots es k + (zeroBoxes es k).card ≤ 20*vertices g := by
  have nz : (zeroBoxes es k).card ≤ vertices g :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have pos := actual_linear_volume mst hm pk small
  omega

end
end UndirectedSSSP.BoxVolume
