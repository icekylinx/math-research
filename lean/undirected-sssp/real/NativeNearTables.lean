import NativeNearComponents

/-! The local shell grid begins at the attained minimum of each actual
near component. A shortest unweighted component path bounds its span by
its own roster. The proof-only shell index is used to verify constant-width
queries in the materialized tables. -/
noncomputable section
namespace UndirectedSSSP.NativeNearTables

open scoped NNReal BigOperators
open NativeNearComponents
open NativeRadialEnvelope (Directed)
open PathBound (Trace)
variable {n m : Nat} (q : Input n m) (hp : 0<q.exponent)

def positiveBase (x : ℝ≥0) := if 0<x then x else 1

def base (a : Block q) := positiveBase (r q (minimum q a))

theorem base_pos (a : Block q) : 0<base q a := by
  unfold base positiveBase
  split <;> positivity

include hp in
theorem factor : 1<k q := one_lt_pow₀ (by norm_num : (1:ℝ≥0)<2) (Nat.ne_of_gt hp)

private theorem preserves {x y : Fin n} (path : Bottleneck.Path (Directed (links q)) x y) (pos : 0<r q x) : 0<r q y := by
  induction path with
  | nil => exact pos
  | cons e _ ih =>
    obtain ⟨_,_,_,close⟩ := (directed q _ _).mp e
    exact ih close.2.1

theorem bottom_le (x : Fin n) (pos : 0<r q x) : base q (block q x)≤r q x := by
  have spec := minimum_spec q (block q x)
  have p := preserves q ((same q x _).mp spec.1.symm) pos
  simpa only [base,positiveBase,ite_eq_left p] using spec.2 x rfl

include hp in
private theorem exists_level (x : Fin n) (pos : 0<r q x) : ∃j : Nat,
    base q (block q x)*k q^j≤r q x ∧ r q x<base q (block q x)*k q^(j+1) := by
  let a := base q (block q x)
  have ap : 0<a := base_pos q _
  have start : 1≤r q x/a := (le_div_iff₀ ap).mpr (by simpa using bottom_le q x pos)
  obtain ⟨j,lo,hi⟩ := exists_nat_pow_near start (factor q hp)
  exact ⟨j,by simpa only [a,mul_comm (k q^j)] using (le_div_iff₀ ap).mp lo,
    by simpa only [a,mul_comm (k q^(j+1))] using (div_lt_iff₀ ap).mp hi⟩

/-- The mathematical index used in proofs of the finite table operations. -/
def ideal (x : Fin n) := if pos : 0<r q x then (exists_level q hp x pos).choose else 0

theorem brackets (x : Fin n) (pos : 0<r q x) :
    base q (block q x)*k q^ideal q hp x≤r q x ∧ r q x<base q (block q x)*k q^(ideal q hp x+1) := by
  rw [ideal,dite_eq_left pos]
  exact (exists_level q hp x pos).choose_spec

theorem root (a : Block q) : ideal q hp (minimum q a)=0 := by
  let u := minimum q a
  by_cases pos : 0<r q u
  · have lower := (brackets q hp u pos).1
    rw [(minimum_spec q a).1] at lower
    have b : base q a=r q u := ite_eq_left pos
    rw [b] at lower
    have le : k q^ideal q hp u≤1 := (mul_le_mul_iff_right₀ pos).mp (by simpa using lower)
    by_contra h
    exact (one_lt_pow₀ (factor q hp) h).not_ge le
  · exact dite_eq_right pos

theorem neighbors {x y} (step : Directed (links q) x y) : ideal q hp y≤ideal q hp x+2 := by
  obtain ⟨_,_,_,px,py,_,upper⟩ := (directed q x y).mp step
  have eq := adjacent q step
  let a := base q (block q x)
  have ux := (brackets q hp x px).2
  have ly := (brackets q hp y py).1
  rw [←eq] at ly
  have positive : 0<k q^2 := pow_pos (zero_lt_one.trans (factor q hp)) _
  have strict : r q y<a*k q^(ideal q hp x+3) := by
    calc
      _ ≤ k q^2*r q x := upper
      _ < k q^2*(a*k q^(ideal q hp x+1)) := mul_lt_mul_of_pos_left ux positive
      _ = _ := by rw [show ideal q hp x+3=(ideal q hp x+1)+2 by omega,pow_add]; ring
  by_contra h
  have lower : ideal q hp x+3≤ideal q hp y := by omega
  exact strict.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (factor q hp).le lower) zero_le).trans ly)

private theorem span {x y vs} (t : Trace (Directed (links q)) x y vs) :
    ideal q hp y≤ideal q hp x+2*vs.length := by
  induction t with
  | nil => simp
  | cons e _ ih => have step := neighbors q hp e; simp only [List.length_cons]; omega

private theorem members {x y vs} (t : Trace (Directed (links q)) x y vs) : x::vs⊆(groups q).get (block q x) := by
  induction t with
  | nil x =>
    intro z h
    obtain rfl := List.mem_singleton.mp h
    exact (member q _ _).mpr rfl
  | @cons x y z vs e _ ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl | rest
    · exact (member q _ _).mpr rfl
    · rw [adjacent q e]; exact ih rest

theorem index_bound (x : Fin n) : ideal q hp x+2≤2*((groups q).get (block q x)).length := by
  let u := minimum q (block q x)
  have eq : block q u=block q x := (minimum_spec q _).1
  obtain ⟨vs,t,disjoint⟩ := PathBound.simple ((same q u x).mp eq)
  have idx := span q hp t
  rw [show ideal q hp u=0 from root q hp _,Nat.zero_add] at idx
  have num := (List.subperm_of_subset disjoint (members q t)).length_le
  rw [eq,List.length_cons] at num
  omega

/-- Each wide entry is separated from the preceding one by `p` real
additions. The array stores just the wide shell tops. -/
def prices (p : Nat) : Nat → ℝ≥0 → List ℝ≥0
  | 0,a => [a]
  | n+1,a => a::prices p n (twice p a)

@[simp] theorem price_length (p n : Nat) (a : ℝ≥0) : (prices p n a).length=n+1 := by
  induction n generalizing a <;> simp [prices, *]

theorem price_read (p n j : Nat) (a : ℝ≥0) (fit : j≤n) : ((prices p n a).toArray[j]?).getD 0=a*(2^p)^j := by
  induction n generalizing j a with
  | zero =>
    obtain rfl : j=0 := by omega
    simp [prices]
  | succ n ih =>
    cases j with
    | zero => simp [prices]
    | succ j =>
      simp only [prices,List.getElem?_toArray,List.getElem?_cons_succ]
      have entry :=  ih j (twice p a) (by omega)
      simpa only [List.getElem?_toArray,twice_eq,pow_succ,mul_assoc,mul_left_comm,mul_comm] using entry

def tables :=
  let cc := parts q
  let rows := BusinessIndex.bucketed (fun x => some (cc.2.owner.get x)) (List.finRange n)
  Vector.ofFn fun a : Fin cc.1 =>
    let sites := rows.get a
    let root := (Geometry.cheapest (fun _ => true) (r q) sites).getD (cc.2.roots.get a)
    (prices q.exponent (2*sites.length) (positiveBase (r q root))).toArray

theorem read (a : Block q) (i : Nat) (fit : i≤2*((groups q).get a).length) :
    (((tables q).get a)[i]?).getD 0=base q a*(k q)^i := by
  have get : (tables q).get a=(prices q.exponent (2*((groups q).get a).length) (base q a)).toArray :=
    Vector.getElem_ofFn a.isLt
  rw [get]
  exact price_read _ _ _ _ fit

theorem additions : (∑ a : Block q,(2*((groups q).get a).length)*q.exponent)=(2*n)*q.exponent := by
  rw [←Finset.sum_mul,←Finset.mul_sum,total]

end UndirectedSSSP.NativeNearTables
