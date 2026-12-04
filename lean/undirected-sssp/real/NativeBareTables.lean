import NativeBareAncestry
import NativeNearTables

/-! The fine bare comparison components each receive a dense doubling
table from their attained minimum radius. The arrays have five slots
per member and one endpoint per component. A boundary between the
minimum and any tree horizon is witnessed by a member whose length
lies between that boundary and seventeen times its value. -/
noncomputable section
namespace UndirectedSSSP.NativeBareTables

open scoped NNReal BigOperators
open Bottleneck (Path)
open LocalArms (Uses)
open NativeBareComponents (comparisonAt)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "bare" => (F).bare
local notation "E" => NativeBareMetrics.rows out eta positive limit nonzero
local notation "flags" => NativeBareComponents.flags out eta positive limit nonzero
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "len" => NativeBarePriceEdges.length out eta positive limit nonzero
local notation "comp" => comparisonAt out eta positive limit nonzero
local notation "parts" => NativeBareComponents.comparison out eta positive limit nonzero
local notation "group" => NativeBareComponents.groups (E) flags
local notation "near" => NativeBareComponents.Comparison out eta positive limit nonzero
abbrev Block := Fin (parts).1

def roots : Vector (Fin Q) (parts).1 :=
  let groups := group
  let fallback := (parts).2.roots
  Vector.ofFn (fun c => (Geometry.cheapest (fun _ => true) rad (groups.get c)).getD (fallback.get c))
local notation "bottom" => (roots out eta positive limit nonzero).get

theorem minimum (c : Block out eta positive limit nonzero) : comp (bottom c)=c ∧ ∀ x,comp x=c → rad (bottom c)≤rad x := by
  let vs := (group).get c
  let a := (parts).2.roots.get c
  have first : comp a=c := (NativeRadialSCC.valid _).root c
  have get (x : Fin Q) : x∈vs ↔ comp x=c := NativeBareComponents.group_at (E) flags c x
  have least := Geometry.cheapest_spec (fun _ : Fin Q => true) rad vs
  obtain ⟨v,hit,_⟩ := least.2 a ((get a).mpr first) rfl
  have eq : bottom c=v := by
    change (Vector.ofFn _).get c=_
    rw [show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt]
    change (Geometry.cheapest (fun _ => true) rad vs).getD _=v
    rw [hit]; rfl
  rw [eq]
  refine ⟨(get v).mp (least.1 v hit).1,?_⟩
  intro y here
  obtain ⟨v',found,bound⟩ := least.2 y ((get y).mpr here) rfl
  exact Option.some.inj (hit.symm.trans found) ▸ bound

def base (c : Block out eta positive limit nonzero) := rad (bottom c)
local notation "origin" => base out eta positive limit nonzero

theorem positive_base (x : Fin Q) (pos : 0<rad x) : 0<origin (comp x) := by
  have path := (NativeBareComponents.comparison_exact out eta positive limit nonzero x _).mp (minimum out eta positive limit nonzero (comp x)).1.symm
  have stable {u v : Fin Q} (p : Path (fun a b => ∃i,Uses bare a i b ∧ near a b) u v) (pos : 0<rad u) : 0<rad v := by
    induction p with
    | nil => exact pos
    | @cons a b c e _ ih =>
      apply ih
      by_contra! no
      have H := (NativeBarePriceEdges.span out eta positive limit nonzero b).2
      rw [le_antisymm no zero_le,mul_zero] at H
      have L := e.choose_spec.2.1
      rw [le_antisymm H zero_le,mul_zero] at L
      exact pos.not_ge L
  exact stable path pos

private theorem touched (g : ℝ≥0) {x y : Fin Q} (p : Path (fun a b => ∃i,Uses bare a i b ∧ near a b) x y)
    (lo : rad x≤16*g) (hi : g≤len y) : ∃z,comp z=comp x ∧ rad z≤16*g ∧ g≤len z := by
  induction p with
  | nil => exact ⟨_,rfl,lo,hi⟩
  | @cons a b c e _ ih =>
    by_cases enough : g≤len a
    · exact ⟨a,rfl,lo,enough⟩
    · obtain ⟨i,inc,close⟩ := e
      have lower : rad b≤16*g := close.2.trans (mul_le_mul_of_nonneg_left (le_of_not_ge enough) (by norm_num))
      obtain ⟨z,cc,small,large⟩ := ih lower hi
      have eq := (NativeBareComponents.comparison_exact out eta positive limit nonzero a b).mpr (.cons ⟨i,inc,close⟩ (.nil _))
      exact ⟨z,cc.trans eq.symm,small,large⟩

theorem witness (x : Fin Q) (b : ℝ≥0) (pos : 0<b) (lo : origin (comp x)≤b) (hi : b≤len x) :
    ∃y,comp y=comp x ∧ b≤len y ∧ len y<17*b := by
  let a := bottom (comp x)
  have root := (minimum out eta positive limit nonzero (comp x)).1
  have path := (NativeBareComponents.comparison_exact out eta positive limit nonzero a x).mp root
  obtain ⟨z,inside,radial,range_⟩ := touched out eta positive limit nonzero b path
    (lo.trans (le_mul_of_one_le_left' (by norm_num))) hi
  obtain ⟨y,both,small,large⟩ := NativeBareAncestry.localize out eta positive limit nonzero z b pos radial range_
  exact ⟨y,both.trans (inside.trans root),small,large⟩

private theorem five_slots {t : Nat} (a : ℝ≥0) (positive : 0<a) (entries : List (Fin t)) (nd : entries.Nodup)
    (cost : Fin t → ℝ≥0) (reward : ∀ j : Fin (5*entries.length+1),∃y∈entries,a*2^(j:Nat)≤cost y ∧ cost y<17*(a*2^(j:Nat))) : False := by
  let chosen (i : Fin (5*entries.length+1)) := (reward i).choose
  let owner (i : Fin (5*entries.length+1)) : ↥entries.toFinset × Fin 5 :=
    (⟨chosen i,List.mem_toFinset.mpr (reward i).choose_spec.1⟩,⟨i.val%5,Nat.mod_lt _ (by decide)⟩)
  have clash {i j : Fin (5*entries.length+1)} (jump : i.val+5≤j.val) (same : chosen i=chosen j) : False := by
    have low := (reward j).choose_spec.2.1
    have high := (reward i).choose_spec.2.2
    change a*2^(j:Nat)≤cost (chosen j) at low
    change cost (chosen i)<17*(a*2^(i:Nat)) at high
    rw [←same] at low
    have multiple : 32*(a*2^(i:Nat))≤a*2^(j:Nat) := calc
      _ = a*2^(i.val+5) := by rw [pow_add]; ring
      _ ≤ a*2^(j:Nat) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) jump) zero_le
    have large : 17*(a*2^(i:Nat))<32*(a*2^(i:Nat)) := mul_lt_mul_of_pos_right (by norm_num) (mul_pos positive (pow_pos (by norm_num) _))
    exact (large.trans_le (multiple.trans low)).not_ge high.le
  have inject : Function.Injective owner := by
    intro i j eq
    have same : chosen i=chosen j := congrArg (fun r : ↥entries.toFinset × Fin 5 => r.1.val) eq
    have mod : i.val%5=j.val%5 := congrArg (fun r : ↥entries.toFinset × Fin 5 => r.2.val) eq
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact clash (by omega) same
    · exact clash (by omega) same.symm
  have mass := Fintype.card_le_of_injective owner inject
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,List.toFinset_card_of_nodup nd] at mass
  omega

theorem horizon (x : Fin Q) (pos : 0<rad x) : len x<origin (comp x)*2^(5*((group).get (comp x)).length) := by
  let c := comp x
  let a := origin c
  let xs := (group).get c
  have ap := positive_base out eta positive limit nonzero x pos
  by_contra! far
  apply five_slots a ap xs (NativeBareComponents.unique (E) flags c) len
  intro j
  have inside : j.val≤5*xs.length := by omega
  have low : a≤a*2^(j:Nat) := le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))
  have high : a*2^(j:Nat)≤len x := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) inside) zero_le).trans far
  obtain ⟨y,part,first,last⟩ := witness out eta positive limit nonzero x _ (mul_pos ap (pow_pos (by norm_num) _)) low high
  exact ⟨y,(NativeBareComponents.group_at (E) flags c y).mpr part,first,last⟩

/-- All arrays are shared by component. A query subsequently reads a range
of its existing array, including the strict successor of its tree horizon. -/
def bank : Vector (Array ℝ≥0) (parts).1 :=
  let gs := group
  let min := roots out eta positive limit nonzero
  let prices := NativeBarePriceEdges.data out eta positive limit nonzero
  Vector.ofFn (fun c => (NativeNearTables.prices 1 (5*(gs.get c).length) (prices.get (min.get c)).radius).toArray)

theorem get (c : Block out eta positive limit nonzero) (j : Nat) (within : j≤5*((group).get c).length) :
    (((bank out eta positive limit nonzero).get c)[j]?).getD 0=origin c*2^j := by
  unfold bank
  rw [show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt]
  change ((NativeNearTables.prices 1 (5*((group).get c).length) (origin c)).toArray[j]?).getD 0=origin c*2^j
  simpa only [pow_one] using NativeNearTables.price_read 1 _ j (origin c) within

private theorem roster_total {a b : Nat} (mark : Fin a → Fin b) (xs : List (Fin a)) :
    (∑ c : Fin b,(xs.filter (fun v => decide (mark v=c))).length)=xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have each (c : Fin b) : ((x::xs).filter (fun v => decide (mark v=c))).length =
        (if mark x=c then 1 else 0)+(xs.filter (fun v => decide (mark v=c))).length := by
      by_cases h : mark x=c <;> simp [h,Nat.add_comm]
    simp only [each,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Nat.add_comm]

theorem total : (∑ c : Block out eta positive limit nonzero,((group).get c).length)=Q := by
  change (∑ c : NativeBareComponents.Block (E) flags,((group).get c).length)=Q
  have each (c : NativeBareComponents.Block (E) flags) :
      (group).get c=(List.finRange Q).filter (fun v => decide (NativeBareComponents.block (E) flags v=c)) := by
    rw [NativeBareComponents.groups,BusinessIndex.bucketed_at]
    simp only [Option.some.injEq]
  simp only [each]
  exact (roster_total (NativeBareComponents.block (E) flags) (List.finRange Q)).trans List.length_finRange

theorem additions : (∑ c : Block out eta positive limit nonzero,5*((group).get c).length)=5*Q := by
  rw [←Finset.mul_sum,total]

theorem storage : (∑ c : Block out eta positive limit nonzero,((bank out eta positive limit nonzero).get c).size)≤6*Q := by
  have sizes (c : Block out eta positive limit nonzero) : ((bank out eta positive limit nonzero).get c).size=5*((group).get c).length+1 := by
    unfold bank
    rw [show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt,List.size_toArray,NativeNearTables.price_length]
  have unique : Function.Injective (parts).2.roots.get := by
    intro i j eq
    exact ((NativeRadialSCC.valid _).root i).symm.trans ((congrArg comp eq).trans ((NativeRadialSCC.valid _).root j))
  have cnt := Fintype.card_le_of_injective _ unique
  simp only [Fintype.card_fin] at cnt
  simp only [sizes,Finset.sum_add_distrib,additions,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

end UndirectedSSSP.NativeBareTables
