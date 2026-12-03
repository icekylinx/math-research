import RangeMin

/-! A direct-address table of Euler-depth shapes. Only differences inside
the queried block are used. The last block can have any positive length. -/
namespace UndirectedSSSP.SignBlocks
open RangeMin

def digit (v : Nat → Int) (i : Nat) := if v i<v (i+1) then 1 else 0
def pack (v : Nat → Int) (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*pack v b k + digit v (b+k)

theorem digit_bound (v : Nat → Int) (i : Nat) : digit v i<2 := by unfold digit;split <;> decide

theorem packed (v : Nat → Int) (b k : Nat) : pack v b k<2^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih => rw [pack,Nat.pow_succ];have := digit_bound v (b+k);omega

def profile (code : Nat) : (k : Nat) → Vector Int (k+1)
  | 0 => Vector.replicate 1 0
  | k+1 =>
    let prev := profile (code/2) k
    prev.push (prev[k] + if code%2=1 then 1 else -1)

def UnitSteps (v : Nat → Int) (n : Nat) := ∀ i, i+1<n → v (i+1)=v i+1 ∨ v (i+1)=v i-1

theorem decoded (v : Nat → Int) (n b k i : Nat) (unit : UnitSteps v n)
    (len : i≤k) (valid : b+i<n) :
    v (b+i) = v b + (profile (pack v b k) k)[i]'(by omega) := by
  induction k generalizing i with
  | zero =>
    have e : i=0 := by omega
    subst i; simp [profile]
  | succ k ih =>
    have hx := digit_bound v (b+k)
    have div : pack v b (k+1)/2=pack v b k := by rw [pack];omega
    have md : pack v b (k+1)%2=digit v (b+k) := by rw [pack];omega
    simp only [profile,div]
    by_cases h : i≤k
    · rw [Vector.getElem_push_lt (by omega)];exact ih i h valid
    · obtain rfl : i=k+1 := by omega
      simp only [Vector.getElem_push_eq,md]
      have prev := ih k (by omega) (by omega)
      have adj := unit (b+k) (by omega)
      rw [←Nat.add_assoc] at *
      rcases adj with up | down
      · have bit : digit v (b+k)=1 := if_pos (by omega)
        simp [bit];omega
      · have bit : digit v (b+k)=0 := if_neg (by omega)
        simp [bit];omega

/-- Each extension writes exactly one prefix argmin. -/
def sweep (v : Nat → Int) (l : Nat) : (t : Nat) → Vector Nat (t+1)
  | 0 => Vector.replicate 1 l
  | t+1 =>
    let prev := sweep v l t
    prev.push (if t<l then l else better v prev[t] (t+1))

theorem sweep_correct (v : Nat → Int) (l t r : Nat) (lr : l≤r) (rt : r≤t) :
    Attains v l (r+1) ((sweep v l t)[r]'(by omega)) := by
  have single (i : Nat) : Attains v i (i+1) i := by
    refine ⟨by omega,by omega,fun j ij ji => ?_⟩
    have : j=i := by omega
    simp [this]
  induction t generalizing r with
  | zero =>
    obtain rfl : r=0 := by omega
    obtain rfl : l=0 := by omega
    simpa [sweep] using single 0
  | succ t ih =>
    by_cases h : r≤t
    · simp only [sweep,Vector.getElem_push_lt (show r<t+1 by omega)]
      exact ih r lr h
    · obtain rfl : r=t+1 := by omega
      rw [sweep,Vector.getElem_push_eq]
      split
      · have e : l=t+1 := by omega
        rw [e]; exact single _
      · exact cover (ih t (by omega) (by omega)) (single (t+1)) (by omega) (by omega) (by omega)

abbrev Rows (k : Nat) := Vector (Vector Nat (k+1)) (k+1)
abbrev Universe (k : Nat) := Vector (Rows k) (2^k)

def values (code k : Nat) :=
  let row := profile code k
  fun i => read row i 0

def shape (code k : Nat) : Rows k :=
  let value := values code k
  Vector.ofFn fun l => sweep value l.val k

def shapes (k : Nat) : Universe k := Vector.ofFn fun c => shape c.val k

def lookup (table : Universe k) (code l r : Nat) :=
  if ok : code<2^k ∧ l<k+1 ∧ r<k+1 then table[code][l][r] else 0

theorem in_shape (code k l r : Nat) (valid : code<2^k) (lr : l≤r) (rk : r≤k) :
    Attains (values code k) l (r+1) (lookup (shapes k) code l r) := by
  simpa [lookup,shapes,shape,valid,show l<k+1 by omega,show r<k+1 by omega] using sweep_correct (values code k) l k r lr rk

theorem block (v : Nat → Int) (n b k l r : Nat) (unit : UnitSteps v n)
    (lr : l≤r) (rk : r≤k) (valid : b+r<n) :
    Attains v (b+l) (b+r+1) (b+lookup (shapes k) (pack v b k) l r) := by
  let c := pack v b k
  let x := lookup (shapes k) c l r
  obtain ⟨lo,hi,opt⟩ := in_shape c k l r (packed ..) lr rk
  change l≤x at lo
  change x<r+1 at hi
  change Attains v (b+l) (b+r+1) (b+x)
  refine ⟨by omega,by omega,fun i bi ir => ?_⟩
  have agree (j : Nat) (jle : j≤r) : v (b+j)=v b+values c k j := by
    simpa [values,RangeMin.read,c,show j<k+1 by omega] using decoded v n b k j unit (by omega) (by omega)
  have left := agree x (by omega)
  have right := agree (i-b) (by omega)
  have ordered : values c k x≤values c k (i-b) := opt (i-b) (by omega) (by omega)
  rw [show b+(i-b)=i by omega] at right
  change v (b+x)≤v i
  omega

end UndirectedSSSP.SignBlocks
