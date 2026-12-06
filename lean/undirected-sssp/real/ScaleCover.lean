import MetricPadding
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Simultaneous padding by deterministic reweighting. A carving pass at
every scale leaves at most one sixth of the remaining vertices unassigned.
The convergence proof counts the actual sets left by the algorithm. -/
namespace UndirectedSSSP.ScaleCover
open scoped NNReal
open Finset MetricBalls
open OriginalSSSP (Edges)
variable {n m : Nat}

def flags : List (Piece n) → Sites n
  | [] => ∅
  | p::ps => (p.outer\p.inner) ∪ flags ps

theorem flags_iff (ps : List (Piece n)) (v : Fin n) :
    v∈flags ps ↔ ∃ p∈ps,v∈p.outer\p.inner := by
  induction ps with
  | nil => simp [flags]
  | cons p ps ih => simp [flags,ih]

theorem union_mass (w : Fin n → Nat) (s t : Sites n) :
    mass w (s∪t) ≤ mass w s + mass w t := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
  change mass w (s∪t)+mass w (s∩t)=mass w s+mass w t at h
  omega

theorem flags_bound (w : Fin n → Nat) (ps : List (Piece n)) :
    mass w (flags ps) ≤ boundary w ps := by
  induction ps with
  | nil => simp [flags,mass,boundary]
  | cons p ps ih =>
    exact (union_mass w (p.outer\p.inner) (flags ps)).trans (Nat.add_le_add_left ih _)

noncomputable def across (es : Edges n m) (w : Fin n → Nat) (q : Nat) : List ℝ≥0 → Sites n
  | [] => ∅
  | d::ds => flags (partition es d w q univ) ∪ across es w q ds
noncomputable section

theorem across_cost (es : Edges n m) (w : Fin n → Nat) (wp : ∀ v,0<w v)
    (q : Nat) (qp : 0<q) (ds : List ℝ≥0) :
    q*mass w (across es w q ds) ≤ ds.length*mass w univ := by
  induction ds with
  | nil => simp [across,mass]
  | cons d ds ih =>
    have one := (Nat.mul_le_mul_left q (flags_bound w (partition es d w q univ))).trans
      (total_charge es d w wp q qp univ)
    have both := Nat.mul_le_mul_left q
      (union_mass w (flags (partition es d w q univ)) (across es w q ds))
    change q*mass w (_∪_) ≤ (ds.length+1)*mass w univ
    rw [Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add] at both
    omega

def boost (base k : Nat) := 2^((base/k).log2+1)

theorem boost_cover (b k : Nat) (kp : 0<k) : b ≤ boost b k*k :=
  Nat.le_of_lt ((Nat.div_lt_iff_lt_mul kp).mp Nat.lt_log2_self)

theorem boost_small {b k : Nat} (kp : 0<k) (fits : k≤b) : boost b k*k ≤ 2*b := by
  have low : 0<b/k := Nat.div_pos fits kp
  have root := Nat.log2_self_le low.ne'
  have fee := Nat.div_mul_le_self b k
  calc
    _ = 2*(2^(b/k).log2*k) := by simp [boost,pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
    _ ≤ 2*((b/k)*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right k root)
    _ ≤ _ := Nat.mul_le_mul_left _ fee

def weight (base : Fin n → Nat) (u : Sites n) (c : Nat) (v : Fin n) :=
  base v + if v∈u then c else 0

theorem weight_sum (base : Fin n → Nat) (u r : Sites n) (c : Nat) :
    mass (weight base u c) r=mass base r + c*(r∩u).card := by
  change r.sum (fun v => base v + if v ∈ u then c else 0) = r.sum base + c * (r ∩ u).card
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have sets : r.filter (fun x => x∈u)=r∩u := by ext;simp
  simp [sets,Nat.mul_comm]

def remainder (es : Edges n m) (base : Fin n → Nat) (ds : List ℝ≥0) (u : Sites n) : Sites n :=
  let c := boost (mass base univ) u.card
  u ∩ across es (weight base u c) (12*ds.length) ds

theorem one_round (es : Edges n m) (base : Fin n → Nat) (bp : ∀ v,0<base v)
    (ds : List ℝ≥0) (dspos : 0<ds.length) (u : Sites n) :
    6*(remainder es base ds u).card ≤ u.card := by
  by_cases empty : u=∅
  · simp [empty,remainder]
  have uPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  let b := mass base univ
  let c := boost b u.card
  let w := weight base u c
  let j := ds.length
  let bad := across es w (12*j) ds
  have cp : 0<c := Nat.pow_pos (by decide)
  have wp (v) : 0<w v := (bp v).trans_le (Nat.le_add_right _ _)
  have total : mass w univ ≤ 2*(c*u.card) := by
    have cover : b≤c*u.card := boost_cover b u.card uPos
    rw [weight_sum,univ_inter]
    change b+c*u.card≤2*(c*u.card)
    omega
  have paid : c*(u∩bad).card ≤ mass w bad := by
    rw [weight_sum,Finset.inter_comm bad]
    exact Nat.le_add_left _ _
  have cost := across_cost es w wp (12*j) (by dsimp [j];omega) ds
  have cnt := (Nat.mul_le_mul_left (12*j) paid).trans (cost.trans (Nat.mul_le_mul_left j total))
  have eq₁ : (12*j)*(c*(u∩bad).card)=(j*c*2)*(6*(u∩bad).card) := by ring
  have eq₂ : j*(2*(c*u.card))=(j*c*2)*u.card := by ring
  rw [eq₁,eq₂] at cnt
  exact Nat.le_of_mul_le_mul_left cnt (Nat.mul_pos (Nat.mul_pos dspos cp) (by decide))


def importance (base : Fin n → Nat) (u : Sites n) :=
  weight base u (boost (mass base univ) u.card)

theorem across_member (es : Edges n m) (w : Fin n → Nat) (q : Nat) {ds : List ℝ≥0}
    {d : ℝ≥0} (level : d∈ds) : flags (partition es d w q univ) ⊆ across es w q ds := by
  induction ds with
  | nil => cases level
  | cons a ds ih =>
    rcases List.mem_cons.mp level with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

theorem clear (es : Edges n m) (base : Fin n → Nat) (ds : List ℝ≥0)
    {u : Sites n} {s : Fin n} (wanted : s∈u) (served : s∉remainder es base ds u)
    {d : ℝ≥0} (level : d∈ds) :
    ∀ p∈partition es d (importance base u) (12*ds.length) univ, s∉p.outer\p.inner := by
  intro p hp flag
  apply served
  apply mem_inter.mpr
  exact ⟨wanted,across_member es _ _ level ((flags_iff _ _).mpr ⟨p,hp,flag⟩)⟩

def rounds (es : Edges n m) (base : Fin n → Nat) (bp : ∀v,0<base v)
    (ds : List ℝ≥0) (pos : 0<ds.length) (u : Sites n) : List (Sites n) :=
  if _ne : u.Nonempty then u :: rounds es base bp ds pos (remainder es base ds u) else []
termination_by u.card
decreasing_by
  have progress := one_round es base bp ds pos u
  have positive := Finset.card_pos.mpr _ne
  omega

theorem served (es : Edges n m) (base : Fin n → Nat) (bp : ∀v,0<base v)
    (ds : List ℝ≥0) (pos : 0<ds.length) (u : Sites n) (s : Fin n) (wanted : s∈u) :
    ∃ a∈rounds es base bp ds pos u, s∈a ∧ s∉remainder es base ds a := by
  induction u using rounds.induct es base bp ds pos with
  | case1 u ne ih =>
    rw [rounds,dif_pos ne]
    by_cases rest : s∈remainder es base ds u
    · obtain ⟨a,h,here,done⟩ := ih rest
      exact ⟨a,List.mem_cons_of_mem _ h,here,done⟩
    · exact ⟨u,List.mem_cons_self,wanted,rest⟩
  | case2 u empty => exact (empty ⟨_,wanted⟩).elim

theorem rounds_cost (es : Edges n m) (base : Fin n → Nat) (bp : ∀v,0<base v)
    (ds : List ℝ≥0) (pos : 0<ds.length) (u : Sites n) :
    2^(rounds es base bp ds pos u).length ≤ 2*u.card+1 := by
  induction u using rounds.induct es base bp ds pos with
  | case1 u ne ih =>
    rw [rounds,dif_pos ne,List.length_cons,pow_succ]
    have card := Finset.card_pos.mpr ne
    have shrink := one_round es base bp ds pos u
    omega
  | case2 u empty => rw [rounds,dif_neg empty];simp

theorem length_log (es : Edges n m) (base : Fin n → Nat) (bp : ∀v,0<base v)
    (ds : List ℝ≥0) (pos : 0<ds.length) (u : Sites n) :
    (rounds es base bp ds pos u).length ≤ (2*u.card+1).log2 :=
  (Nat.le_log2 (by omega)).mpr (rounds_cost es base bp ds pos u)

def assigned (es : Edges n m) (base : Fin n → Nat) (bp : ∀v,0<base v)
    (ds : List ℝ≥0) (pos : 0<ds.length) (s : Fin n) : Sites n :=
  ((rounds es base bp ds pos univ).find?
    (fun a => decide (s∈a ∧ s∉remainder es base ds a))).getD ∅

theorem assigned_spec (es : Edges n m) (base : Fin n → Nat) (bp : ∀v,0<base v)
    (ds : List ℝ≥0) (pos : 0<ds.length) (s : Fin n) :
    let a := assigned es base bp ds pos s
    s∈a ∧ s∉remainder es base ds a := by
  let test := fun a => decide (s∈a ∧ s∉remainder es base ds a)
  obtain ⟨a,ha,good⟩ := served es base bp ds pos univ s (mem_univ _)
  unfold assigned
  cases h : (rounds es base bp ds pos univ).find? test with
  | none => exact (List.find?_eq_none.mp h a ha (decide_eq_true good)).elim
  | some t =>
    change s∈(some t).getD ∅ ∧ s∉remainder es base ds ((some t).getD ∅)
    exact of_decide_eq_true (List.find?_some (p := test) h)

theorem simultaneous (es : Edges n m) (base : Fin n → Nat) (bp : ∀v,0<base v)
    (ds : List ℝ≥0) (pos : 0<ds.length) (s v : Fin n) {d len : ℝ≥0} (scale : d∈ds)
    (distance : OriginalSSSP.labels es s v=some len) (small : len≤d) :
    let a := assigned es base bp ds pos s
    ∃ p∈partition es d (importance base a) (12*ds.length) univ, s∈p.middle ∧ v∈p.middle := by
  have ⟨wanted,seen⟩ := assigned_spec es base bp ds pos s
  exact MetricPadding.metric_padded es _ _ d s v distance small
    (clear es base ds wanted seen scale)

end
end UndirectedSSSP.ScaleCover
