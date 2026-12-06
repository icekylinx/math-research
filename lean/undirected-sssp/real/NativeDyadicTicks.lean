import NativeIntegerBuckets

/-! Order dyadic clock ticks by two direct-address integer passes.
A tick with width rank i and local ordinal j has coordinate j times
two to the i. Only the ordinal is normalized. Its mantissa and the
combined exponent both have a number of possible keys linear in the
numbers of ranks and emitted ticks. -/
namespace UndirectedSSSP.NativeDyadicTicks

structure Tick (r s : Nat) where
  rank : Fin (r+1)
  tick : Fin (s+1)
deriving DecidableEq

variable {r s : Nat}

/-- Mathematical coordinate, which can have a large binary magnitude. -/
def value (t : Tick r s) : Nat := t.tick.val*2^t.rank.val

def exp (t : Tick r s) : Fin (r+s+2) :=
  if t.tick=0 then 0 else
    ⟨t.rank.val+t.tick.val.log2+1,by
      have := Nat.log2_le_self t.tick.val
      have := t.tick.isLt
      have := t.rank.isLt
      omega⟩

private theorem log_bound (j : Fin (s+1)) : j.val.log2≤(s+1).log2 := by
  by_cases z : j.val=0
  · simp [z]
  · exact (Nat.le_log2 (Nat.succ_ne_zero s)).mpr ((Nat.log2_self_le z).trans j.isLt.le)

private theorem upper (j : Fin (s+1)) :
    (j.val <<< ((s+1).log2-j.val.log2)) < 2*(s+1) := by
  have le := log_bound j
  have sum : j.val.log2+1+((s+1).log2-j.val.log2)=(s+1).log2+1 := by omega
  have bound := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=j.val)) (Nat.two_pow_pos ((s+1).log2-j.val.log2))
  rw [←Nat.pow_add,sum,Nat.pow_succ] at bound
  rw [Nat.shiftLeft_eq]
  exact bound.trans_le (by nlinarith [Nat.log2_self_le (Nat.succ_ne_zero s)])

def mantissa (t : Tick r s) : Fin (2*(s+1)) :=
  ⟨t.tick.val <<< ((s+1).log2-t.tick.val.log2),upper t.tick⟩

private theorem bin (t : Tick r s) (pos : t.tick≠0) :
    2^(t.rank.val+t.tick.val.log2)≤value t ∧ value t<2^(t.rank.val+t.tick.val.log2+1) := by
  have z : t.tick.val≠0 := fun zero => pos (Fin.ext zero)
  have l := Nat.mul_le_mul_right (2^t.rank.val) (Nat.log2_self_le z)
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=t.tick.val)) (Nat.two_pow_pos t.rank.val)
  rw [←Nat.pow_add] at l h
  have swap : t.tick.val.log2+1+t.rank.val=t.rank.val+t.tick.val.log2+1 := by omega
  exact ⟨(Nat.add_comm t.tick.val.log2 t.rank.val) ▸ l, swap ▸ h⟩

private theorem aligned (t : Tick r s) :
    (mantissa t).val*2^(t.rank.val+t.tick.val.log2)=value t*2^(s+1).log2 := by
  have le := log_bound t.tick
  change (t.tick.val <<< ((s+1).log2-t.tick.val.log2))*2^(t.rank.val+t.tick.val.log2)=(t.tick.val*2^t.rank.val)*2^(s+1).log2
  simp only [Nat.shiftLeft_eq,Nat.mul_assoc,←Nat.pow_add]
  congr 2
  omega

/-- The bounded integer representation preserves the full physical
coordinate order, including equality across different clock widths. -/
theorem order_iff (a b : Tick r s) :
    value a≤value b ↔ exp a<exp b ∨ exp a=exp b ∧ mantissa a≤mantissa b := by
  by_cases az : a.tick=0
  · constructor
    · intro _
      by_cases bz : b.tick=0
      · right
        refine ⟨by simp [exp,az,bz],?_⟩
        change a.tick.val <<< _ ≤ b.tick.val <<< _
        simp [az,bz]
      · left
        change (exp a).val<(exp b).val
        simp [exp,az,bz]
    · intro _
      simp [value,az]
  by_cases bz : b.tick=0
  · have av : 0<value a := Nat.mul_pos (Nat.pos_of_ne_zero (fun h => az (Fin.ext h))) (Nat.two_pow_pos _)
    have bv : value b=0 := by simp [value,bz]
    have ae : 0<(exp a).val := by simp [exp,az]
    have be : (exp b).val=0 := by simp [exp,bz]
    constructor
    · intro le
      omega
    · rintro (h|⟨h,_⟩)
      · change (exp a).val<(exp b).val at h
        omega
      · have same := congrArg Fin.val h
        omega
  have ae : (exp a).val=a.rank.val+a.tick.val.log2+1 := by simp [exp,az]
  have be : (exp b).val=b.rank.val+b.tick.val.log2+1 := by simp [exp,bz]
  have lower (x y : Tick r s) (xp : x.tick≠0) (yp : y.tick≠0) (h : x.rank.val+x.tick.val.log2<y.rank.val+y.tick.val.log2) : value x<value y :=
    ((bin x xp).2.trans_le (Nat.pow_le_pow_right (by decide) h)).trans_le (bin y yp).1
  have equal (h : (exp a).val=(exp b).val) : value a≤value b ↔ mantissa a≤mantissa b := by
    have same : a.rank.val+a.tick.val.log2=b.rank.val+b.tick.val.log2 := by omega
    have l := aligned a
    have u := aligned b
    rw [←same] at u
    change _ ↔ (mantissa a).val≤(mantissa b).val
    constructor
    · intro h
      apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (a.rank.val+a.tick.val.log2))).mp
      rw [l,u]
      exact Nat.mul_le_mul_right _ h
    · intro h
      apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (s+1).log2)).mp
      rw [←l,←u]
      exact Nat.mul_le_mul_right _ h
  constructor
  · intro h
    rcases lt_trichotomy (exp a).val (exp b).val with lt|eq|gt
    · left; exact lt
    · right; exact ⟨Fin.ext eq,(equal eq).mp h⟩
    · exact False.elim ((lower b a bz az (by omega)).not_ge h)
  · rintro (h|⟨h,l⟩)
    · change (exp a).val<(exp b).val at h
      exact (lower a b az bz (by omega)).le
    · exact (equal (congrArg Fin.val h)).mpr l

/-- The two bucket passes preserve labels and retain all tied ticks. -/
noncomputable def order {A : Type*} (key : A → Tick r s) (xs : List A) :=
  NativeIntegerBuckets.pair (exp ∘ key) (mantissa ∘ key) xs

theorem perm {A : Type*} (key : A → Tick r s) (xs : List A) :
    (order key xs).Perm xs := NativeIntegerBuckets.pair_perm _ _ _

theorem sorted {A : Type*} (key : A → Tick r s) (xs : List A) :
    (order key xs).Pairwise (fun a b => value (key a)≤value (key b)) :=
  (NativeIntegerBuckets.pair_sorted (exp ∘ key) (mantissa ∘ key) xs).imp (fun h => (order_iff _ _).mpr h)

theorem cells {A : Type*} (key : A → Tick r s) (xs : List A) :
    NativeIntegerBuckets.cells (mantissa ∘ key) xs+
      NativeIntegerBuckets.cells (exp ∘ key) (NativeIntegerBuckets.order (mantissa ∘ key) xs)=
      r+3*s+4+4*xs.length := by
  rw [NativeIntegerBuckets.pair_cells]
  omega

end UndirectedSSSP.NativeDyadicTicks
