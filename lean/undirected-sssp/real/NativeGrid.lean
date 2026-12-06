import LocalPlacement
import MarkOctaves

/-! The near components and their actual local dyadic origins are built
from the numbered graph. A wide shell groups p consecutive local doublings. -/
namespace UndirectedSSSP.NativeGrid
open LocalCopies LocalPlacement
open OriginalSSSP (Edges)
open LocalArms (Uses)
open scoped NNReal
noncomputable section
variable {n m : Nat}

def record (es : Edges n m) (i : Fin m) : Kruskal.Edge (Fin n) ℝ≥0 :=
  ⟨(es.get i).left,(es.get i).weight,(es.get i).right⟩

def joined (r : Fin n → ℝ≥0) (k : ℝ≥0) (x y : Fin n) : Prop :=
  0<r x ∧ 0<r y ∧ r x≤k^2*r y ∧ r y≤k^2*r x

instance (r : Fin n → ℝ≥0) (k : ℝ≥0) (x y : Fin n) : Decidable (joined r k x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

def stream (es : Edges n m) (r : Fin n → ℝ≥0) (k : ℝ≥0) (mac : Fin m → Bool) :=
  ((List.finRange m).filter (fun i => decide (mac i=false ∧ joined r k (es.get i).left (es.get i).right))).map (record es)

def component (es : Edges n m) (r : Fin n → ℝ≥0) (k : ℝ≥0) (mac : Fin m → Bool) :=
  NearGraph.components (stream es r k mac)

theorem actual_union {es : Edges n m} {r : Fin n → ℝ≥0} {k : ℝ≥0} {mac : Fin m → Bool}
    {x y id} (inc : Uses es x id y) (rad : mac id=false) (close : joined r k x y) :
    component es r k mac x=component es r k mac y := by
  obtain ⟨e,he,_,dir⟩ := inc
  have eq : es.get id=e := Option.some.inj he
  subst e
  have canonical : joined r k (es.get id).left (es.get id).right := by
    rcases dir with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v]; exact close
    · rw [u,v]; exact ⟨close.2.1,close.1,close.2.2.2,close.2.2.1⟩
  have mem : record es id∈stream es r k mac := List.mem_map.mpr ⟨id,List.mem_filter.mpr
    ⟨FiniteMetric.member_range _,decide_eq_true ⟨rad,canonical⟩⟩,rfl⟩
  apply NearGraph.components_join (w := (es.get id).weight)
  refine ⟨record es id,mem,rfl,?_⟩
  rcases dir with ⟨u,v⟩ | ⟨u,v⟩
  · exact .inl ⟨u.symm,v.symm⟩
  · exact .inr ⟨v.symm,u.symm⟩

def positives (c : Fin n → Fin n) (r : Fin n → ℝ≥0) (u : Fin n) :=
  (List.finRange n).filter (fun v => decide (c v=u ∧ 0<r v))

def origin (c : Fin n → Fin n) (r : Fin n → ℝ≥0) (u : Fin n) : ℝ≥0 :=
  ((Geometry.cheapest (fun _ => true) r (positives c r u)).map r).getD 1

theorem origin_pos (c : Fin n → Fin n) (r : Fin n → ℝ≥0) (u : Fin n) : 0<origin c r u := by
  unfold origin
  cases h : Geometry.cheapest (fun _ => true) r (positives c r u) with
  | none => simp
  | some t =>
    have inside := ((Geometry.cheapest_spec (fun _ => true) r (positives c r u)).1 t h).1
    exact (of_decide_eq_true (List.mem_filter.mp inside).2).2

def cap (r : Fin n → ℝ≥0) : List (Fin n) → ℝ≥0
  | [] => 0
  | v::vs => max (r v) (cap r vs)

theorem within_cap (r : Fin n → ℝ≥0) {v : Fin n} {vs : List (Fin n)} (hm : v∈vs) : r v≤cap r vs := by
  induction vs with
  | nil => cases hm
  | cons z zs ih =>
    rcases List.mem_cons.mp hm with rfl | rest
    · exact le_max_left _ _
    · exact (ih rest).trans (le_max_right _ _)

theorem span {c : Fin n → Fin n} {r : Fin n → ℝ≥0} (x : Fin n) (positive : 0<r x) :
    origin c r (c x)≤r x ∧ r x≤cap r (positives c r (c x)) := by
  have present : x∈positives c r (c x) :=
    List.mem_filter.mpr ⟨FiniteMetric.member_range _,decide_eq_true ⟨rfl,positive⟩⟩
  obtain ⟨q,found,least⟩ :=
    (Geometry.cheapest_spec (fun _ => true) r (positives c r (c x))).2 x present rfl
  exact ⟨by simpa [origin,found] using least, within_cap r present⟩

def index (a cap q : ℝ≥0) (positive : 0<a) : Nat :=
  let length := MarkOctaves.steps a cap positive
  (DyadicTable.locate (MarkOctaves.entries a length) 0 q 0 length).1

theorem narrow {a cap q : ℝ≥0} (positive : 0<a) (lo : a≤q) (hi : q≤cap) :
    a*2^(index a cap q positive)≤q ∧ q<a*2^(index a cap q positive+1) := by
  let N := MarkOctaves.steps a cap positive
  let reg := fun i : Nat => ((MarkOctaves.entries a N)[i]?).getD 0
  let i := index a cap q positive
  have start : reg 0≤q := by simpa [reg,MarkOctaves.entry_price a N 0 (Nat.zero_le _)] using lo
  have within : i≤N := by
    change (DyadicTable.predecessor reg q 0 N).1 ≤ N
    simpa only [Nat.zero_add] using (DyadicTable.predecessor_spec reg q 0 N start).2.1
  have atI : MarkOctaves.query a q N=a*2^i := MarkOctaves.entry_price a N i within
  have h := MarkOctaves.query_bracket positive lo hi
  change MarkOctaves.query a q N≤q ∧ q<2*MarkOctaves.query a q N at h
  rw [atI] at h
  refine ⟨h.1,?_⟩
  convert h.2 using 1
  rw [pow_succ]
  ring

/-- A direct indexed local query on the materialized doubling array,
followed by an unsigned integer quotient. -/
def level (c : Fin n → Fin n) (r : Fin n → ℝ≥0) (p : Nat) (x : Fin n) :=
  index (origin c r (c x)) (cap r (positives c r (c x))) (r x) (origin_pos _ _ _) / p

theorem wide {c : Fin n → Fin n} {r : Fin n → ℝ≥0} (p : Nat) (hp : 0<p) (x : Fin n) (pos : 0<r x) :
    origin c r (c x)*(2^p)^(level c r p x)≤r x ∧
    r x<origin c r (c x)*(2^p)^(level c r p x+1) := by
  let a := origin c r (c x)
  let m := cap r (positives c r (c x))
  let i := index a m (r x) (origin_pos _ _ _)
  obtain ⟨lo,hi⟩ := span (c := c) x pos
  obtain ⟨lower,upper⟩ := narrow (origin_pos c r (c x)) lo hi
  change a*2^i≤r x at lower
  change r x<a*2^(i+1) at upper
  change a*(2^p)^(i/p)≤r x ∧ r x<a*(2^p)^(i/p+1)
  rw [←pow_mul,←pow_mul]
  have divLow : p*(i/p)≤i := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self i p
  have residue := Nat.mod_add_div i p
  have modLow := Nat.mod_lt i hp
  have divHigh : i+1≤p*(i/p+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0)≤2) divLow) (show 0 ≤ a from zero_le)).trans lower,
    upper.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0)≤2) divHigh) (show 0 ≤ a from zero_le))⟩

def mesh (es : Edges n m) (r : Fin n → ℝ≥0) (mac : Fin m → Bool) (p : Nat) (hp : 0<p) : Mesh n :=
  let c := component es r (2^p) mac
  { radius := fun v => r v
    factor := (2:ℝ)^p
    component := c
    bottom := fun u => origin c r u
    level := level c r p
    nonnegative := fun v => (r v).property
    one := one_le_pow₀ (by norm_num)
    basePositive := fun u => by exact_mod_cast origin_pos c r u
    lower := fun x hx => by exact_mod_cast (wide (c := c) p hp x (by exact_mod_cast hx : 0<r x)).1
    upper := fun x hx => by exact_mod_cast (wide (c := c) p hp x (by exact_mod_cast hx : 0<r x)).2 }

theorem names (es : Edges n m) (r : Fin n → ℝ≥0) (mac : Fin m → Bool) (p : Nat) (hp : 0<p) :
    NamesNear es (mesh es r mac p hp) mac := by
  intro x y id inc low px py a b
  apply actual_union (k := (2:ℝ≥0)^p) inc low
  change (r x:ℝ)≤((2:ℝ)^p)^2*(r y:ℝ) at a
  change (r y:ℝ)≤((2:ℝ)^p)^2*(r x:ℝ) at b
  exact ⟨by exact_mod_cast px,by exact_mod_cast py,by exact_mod_cast a,by exact_mod_cast b⟩

end
end UndirectedSSSP.NativeGrid
