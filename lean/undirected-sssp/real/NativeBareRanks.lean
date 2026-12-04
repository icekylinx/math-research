import NativeBareTables

/-! A bounded predecessor lookup on the shared bare grids. From a
neighbor's radius index, a new radius and the strict successor of its
own tree length each use a search among O(log h) nearby indices. -/
noncomputable section
namespace UndirectedSSSP.NativeBareRanks

open scoped NNReal
open NativeBareTables (Block)
open LocalArms (Uses)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "bare" => (F).bare
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "len" => NativeBarePriceEdges.length out eta positive limit nonzero
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero
local notation "origin" => NativeBareTables.base out eta positive limit nonzero
local notation "arrays" => NativeBareTables.bank out eta positive limit nonzero
local notation "parts" => NativeBareComponents.comparison out eta positive limit nonzero
local notation "flags" => NativeBareComponents.flags out eta positive limit nonzero
local notation "groups" => NativeBareComponents.groups (NativeBareMetrics.rows out eta positive limit nonzero) flags
local notation "near" => NativeBareComponents.Comparison out eta positive limit nonzero
local notation "cap" => ReferencePivots.cap n

/-- This mathematical index is only used in correctness statements. -/
private theorem exists_floor (a v : ℝ≥0) (pos : 0<a) (start : a≤v) : ∃i : Nat,a*2^i≤v ∧ v<a*2^(i+1) := by
  have low : 1≤v/a := (le_div_iff₀ pos).mpr (by simpa using start)
  obtain ⟨j,l,r⟩ := exists_nat_pow_near low (by norm_num : (1:ℝ≥0)<2)
  exact ⟨j,by simpa only [mul_comm ((2:ℝ≥0)^j)] using (le_div_iff₀ pos).mp l,
    by simpa only [mul_comm ((2:ℝ≥0)^(j+1))] using (div_lt_iff₀ pos).mp r⟩

def level (a v : ℝ≥0) := if good : 0<a ∧ a≤v then (exists_floor a v good.1 good.2).choose else 0

theorem bracket (a v : ℝ≥0) (pos : 0<a) (low : a≤v) :
    a*2^(level a v)≤v ∧ v<a*2^(level a v+1) := by
  rw [level,dite_eq_left (And.intro pos low)]
  exact (exists_floor a v pos low).choose_spec

theorem same (a v : ℝ≥0) {i j : Nat} (l : a*2^i≤v) (r : v<a*2^(i+1))
    (l' : a*2^j≤v) (r' : v<a*2^(j+1)) : i=j := by
  have mono {p q : Nat} (h : p≤q) : a*2^p≤a*2^q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) zero_le
  by_contra ne
  rcases lt_or_gt_of_ne ne with smaller|larger
  · exact r.not_ge ((mono smaller).trans l')
  · exact r'.not_ge ((mono larger).trans l)

def jump (n : Nat) := 4+Accounting.bits (ReferencePivots.cap n)
def fee (n : Nat) := Accounting.bits (2*jump n)

theorem fee_bound (n : Nat) : fee n≤Accounting.T n+8 := by
  let b := Accounting.bits (n+2)
  let t := Accounting.bits b
  have bits : b≤2^t := (Nat.lt_log2_self (n:=b)).le
  have cap_ : ReferencePivots.cap n≤2^(64*t) := by
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left bits 64
  have lg := LocalCosts.bits_mono cap_
  change Accounting.bits (ReferencePivots.cap n)≤(2^(64*t)).log2+1 at lg
  rw [Nat.log2_two_pow] at lg
  have tpos : 1≤t := Accounting.bits_pos _
  have size : 2*jump n≤256*t := by unfold jump; omega
  have limit : 256*t<2^(Accounting.bits t+8) := by
    rw [Nat.pow_add]
    have h : t<2^(Accounting.bits t) := Nat.lt_log2_self
    omega
  have strict := size.trans_lt limit
  have log := (Nat.log2_lt (by have h := Accounting.bits_pos (ReferencePivots.cap n); unfold jump; omega)).mpr strict
  change (2*jump n).log2+1≤Accounting.bits t+8
  omega

def checked (grid : Array ℝ≥0) (v : ℝ≥0) (hint margin : Nat) :=
  let lo := hint-margin
  let hi := min (grid.size-1) (hint+margin)
  DyadicTable.locate grid 0 v lo (hi-lo)

theorem comparisons (grid : Array ℝ≥0) (v : ℝ≥0) (hint : Nat) : (checked grid v hint (jump n)).2≤fee n := by
  apply (DyadicTable.comparisons ..).trans
  have inside : min (grid.size-1) (hint+jump n)-(hint-jump n)≤2*jump n := by omega
  have log := LocalCosts.bits_mono inside
  unfold DyadicTable.bits
  split
  · exact Nat.zero_le _
  · exact log

private theorem checked_at (grid : Array ℝ≥0) (a v : ℝ≥0) {hint margin target : Nat}
    (registered : ∀j≤grid.size-1,grid[j]?.getD 0=a*2^j)
    (floor : a*2^target≤v) (ceil : v<a*2^(target+1)) (fits : target≤grid.size-1)
    (up : target≤hint+margin) (down : hint≤target+margin) : (checked grid v hint margin).1=target := by
  let lo := hint-margin
  let hi := min (grid.size-1) (hint+margin)
  let get := fun j : Nat => grid[j]?.getD 0
  let f := DyadicTable.predecessor get v lo (hi-lo)
  have interval : lo≤target ∧ target≤hi := by dsimp [lo,hi]; omega
  have read {j : Nat} (bounded : j≤hi) : get j=a*2^j := registered j (bounded.trans (min_le_left _ _))
  have ascend {i j : Nat} (h : i≤j) : a*2^i≤a*2^j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) zero_le
  have start : get lo≤v := (read (interval.1.trans interval.2)) ▸ (ascend interval.1).trans floor
  have rule := DyadicTable.predecessor_spec get v lo (hi-lo) start
  change lo≤f.1 ∧ f.1≤lo+(hi-lo) ∧ get f.1≤v ∧ (f.1=lo+(hi-lo) ∨ v<get (f.1+1)) at rule
  rw [show lo+(hi-lo)=hi by omega] at rule
  change f.1=target
  by_contra ne
  rcases lt_or_gt_of_ne ne with early|late
  · rcases rule.2.2.2 with endAt|next
    · omega
    · rw [read (early.trans_le interval.2)] at next
      exact next.not_ge ((ascend early).trans floor)
  · have low := rule.2.2.1
    rw [read rule.2.1] at low
    exact ceil.not_ge ((ascend late).trans low)

def rIndex (x : Fin Q) := level (origin (comp x)) (rad x)
def lIndex (x : Fin Q) := level (origin (comp x)) (len x)
local notation "ri" => rIndex out eta positive limit nonzero
local notation "li" => lIndex out eta positive limit nonzero

private theorem base_low (x : Fin Q) : origin (comp x)≤rad x := (NativeBareTables.minimum out eta positive limit nonzero (comp x)).2 x rfl

theorem radius_brackets (x : Fin Q) (pos : 0<rad x) : origin (comp x)*2^(ri x)≤rad x ∧ rad x<origin (comp x)*2^(ri x+1) :=
  bracket _ _ (NativeBareTables.positive_base out eta positive limit nonzero x pos) (base_low out eta positive limit nonzero x)

theorem length_brackets (x : Fin Q) (pos : 0<rad x) : origin (comp x)*2^(li x)≤len x ∧ len x<origin (comp x)*2^(li x+1) :=
  bracket _ _ (NativeBareTables.positive_base out eta positive limit nonzero x pos)
    ((base_low out eta positive limit nonzero x).trans (NativeBarePriceEdges.span out eta positive limit nonzero x).1)

private theorem distance {a u v : ℝ≥0} {i j margin : Nat} (upper : u<a*2^(i+1)) (lower : a*2^j≤v)
    (relative : v≤(2:ℝ≥0)^margin*u) : j≤i+margin := by
  by_contra! large
  have pos : 0<(2:ℝ≥0)^margin := pow_pos (by norm_num) _
  have price := relative.trans_lt (mul_lt_mul_of_pos_left upper pos)
  have prod : (2:ℝ≥0)^margin*(a*2^(i+1))=a*2^(i+1+margin) := by rw [pow_add (2:ℝ≥0) (i+1) margin]; ac_rfl
  rw [prod] at price
  have inc : i+1+margin≤j := by omega
  have mono : (2:ℝ≥0)^(i+1+margin)≤2^j := pow_le_pow_right₀ (by norm_num) inc
  exact price.not_ge ((mul_le_mul_of_nonneg_left mono zero_le).trans lower)

private theorem scale : (16:ℝ≥0)*cap≤(2:ℝ≥0)^(jump n) := by
  let C := ReferencePivots.cap n
  have h : C≤2^(Accounting.bits C) := Nat.lt_log2_self.le
  have real : (C:ℝ≥0)≤(2:ℝ≥0)^(Accounting.bits C) := by exact_mod_cast h
  calc 16*(C:ℝ≥0) ≤ 16*((2:ℝ≥0)^(Accounting.bits C)) := mul_le_mul_of_nonneg_left real (by norm_num)
       _ = _ := by rw [jump,pow_add]; norm_num1; rfl

theorem places {x y : Fin Q} {i} (e : Uses bare x i y) (overlap : near x y)
    (pos : 0<rad x) (positiveY : 0<rad y) : ri y≤ri x+jump n := by
  have eq := (NativeBareComponents.comparison_exact out eta positive limit nonzero x y).mpr (.cons ⟨i,e,overlap⟩ (.nil _))
  have small := (radius_brackets out eta positive limit nonzero y positiveY).1
  rw [←eq] at small
  apply distance (radius_brackets out eta positive limit nonzero x pos).2 small
  calc
    rad y ≤ 16*len x := overlap.2
    _ ≤ 16*((cap:ℝ≥0)*rad x) := mul_le_mul_of_nonneg_left (NativeBarePriceEdges.span out eta positive limit nonzero x).2 (by norm_num)
    _ = (16*cap)*rad x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scale zero_le

theorem length_places (x : Fin Q) (pos : 0<rad x) : ri x≤li x ∧ li x≤ri x+jump n := by
  have lo := radius_brackets out eta positive limit nonzero x pos
  have hi := length_brackets out eta positive limit nonzero x pos
  have values := NativeBarePriceEdges.span out eta positive limit nonzero x
  refine ⟨?_,distance lo.2 hi.1 (values.2.trans (mul_le_mul_of_nonneg_right ?_ zero_le))⟩
  · by_contra! late
    exact hi.2.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) late) zero_le).trans (lo.1.trans values.1))
  · exact (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0)≤16)).trans scale

theorem table_size (x : Fin Q) : ((arrays).get (comp x)).size-1=5*((groups).get (comp x)).length := by
  unfold NativeBareTables.bank
  rw [show (Vector.ofFn _).get (comp x)=_ from Vector.getElem_ofFn (comp x).isLt,List.size_toArray,NativeNearTables.price_length]
  rfl

theorem indices (x : Fin Q) (pos : 0<rad x) : li x+1≤((arrays).get (comp x)).size-1 := by
  rw [table_size]
  by_contra! tooHigh
  have endAt := NativeBareTables.horizon out eta positive limit nonzero x pos
  have below := (length_brackets out eta positive limit nonzero x pos).1
  exact endAt.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : 5*((groups).get (comp x)).length≤li x)) zero_le).trans below)

def query (upper : Bool) :=
  let shared := NativeBareTables.bank out eta positive limit nonzero
  let cats := (parts).2.owner
  let data := NativeBarePriceEdges.data out eta positive limit nonzero
  let margin := jump n
  fun x hint => let r := data.get x
                if r.radius=0 then (0,0) else checked (shared.get (cats.get x)) (if upper then r.length else r.radius) hint margin

theorem fee_at (upper : Bool) (x : Fin Q) (j : Nat) : (query out eta positive limit nonzero upper x j).2≤fee n := by
  let data := NativeBarePriceEdges.data out eta positive limit nonzero
  by_cases z : (data.get x).radius=0
  · simp only [query,show (NativeBarePriceEdges.data out eta positive limit nonzero).get x=data.get x from rfl,z,ite_true,Nat.zero_le]
  · change (if (data.get x).radius=0 then (0,0) else checked ((arrays).get (comp x))
      (if upper then (data.get x).length else (data.get x).radius) j (jump n)).2≤fee n
    rw [ite_eq_right z]
    exact comparisons _ _ _

theorem neighbor {x y : Fin Q} {i} (e : Uses bare x i y) (overlap : near x y) :
    (query out eta positive limit nonzero false y (ri x)).1=ri y := by
  by_cases zy : rad y=0
  · have no : ¬(0<origin (comp y) ∧ origin (comp y)≤rad y) := fun ⟨p,r⟩ => p.not_ge (zy ▸ r)
    simp only [query,show ((NativeBarePriceEdges.data out eta positive limit nonzero).get y).radius=0 from zy,ite_true,rIndex,level,dite_eq_right no]
  · have py : 0<rad y := lt_of_le_of_ne zero_le (Ne.symm zy)
    have px : 0<rad x := by
      by_contra! h
      have cap_ := (NativeBarePriceEdges.span out eta positive limit nonzero x).2
      rw [le_antisymm h zero_le,mul_zero] at cap_
      have impossible := overlap.2
      rw [le_antisymm cap_ zero_le,mul_zero] at impossible
      exact py.not_ge impossible
    obtain ⟨down,up⟩ := radius_brackets out eta positive limit nonzero y py
    simp only [query,show ((NativeBarePriceEdges.data out eta positive limit nonzero).get y).radius≠0 from zy,ite_false,Bool.false_eq_true]
    apply checked_at _ (origin (comp y)) _ (fun j hj => NativeBareTables.get out eta positive limit nonzero _ j ((table_size out eta positive limit nonzero y) ▸ hj)) down up
    · exact (length_places out eta positive limit nonzero y py).1.trans ((Nat.le_succ _).trans (indices out eta positive limit nonzero y py))
    · exact places out eta positive limit nonzero e overlap px py
    · exact places out eta positive limit nonzero e.reverse ⟨overlap.2,overlap.1⟩ py px

theorem upper {x : Fin Q} (pos : 0<rad x) : (query out eta positive limit nonzero true x (ri x)).1=li x := by
  obtain ⟨floor,ceil⟩ := length_brackets out eta positive limit nonzero x pos
  simp only [query,show ((NativeBarePriceEdges.data out eta positive limit nonzero).get x).radius≠0 from pos.ne',ite_false,ite_true]
  apply checked_at _ (origin (comp x)) _ (fun j hj => NativeBareTables.get out eta positive limit nonzero _ j ((table_size out eta positive limit nonzero x) ▸ hj)) floor ceil
  · exact (Nat.le_succ _).trans (indices out eta positive limit nonzero x pos)
  · exact (length_places out eta positive limit nonzero x pos).2
  · exact (length_places out eta positive limit nonzero x pos).1.trans (Nat.le_add_right _ _)

end UndirectedSSSP.NativeBareRanks
