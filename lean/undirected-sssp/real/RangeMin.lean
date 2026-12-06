import Std

/-! Static range minima. Each stored entry is an input position. The query
uses two overlapping power-of-two intervals and returns a genuine minimizer. -/
namespace UndirectedSSSP.RangeMin

def read (row : Vector α n) (i : Nat) (fallback : α) := if h : i<n then row[i] else fallback

def better (value : Nat → Int) (x y : Nat) := if value x≤value y then x else y

def Attains (value : Nat → Int) (l r x : Nat) :=
  l≤x ∧ x<r ∧ ∀ i, l≤i → i<r → value x≤value i

theorem cover {v : Nat → Int} {l a b r x y : Nat}
    (hx : Attains v l b x) (hy : Attains v a r y) (la : l≤a) (br : b≤r) (ab : a≤b) :
    Attains v l r (better v x y) := by
  obtain ⟨xl,xr,X⟩ := hx
  obtain ⟨yl,yr,Y⟩ := hy
  unfold better
  split
  · rename_i h
    refine ⟨xl,by omega,fun i li ir => ?_⟩
    by_cases t : i<b
    · exact X i li t
    · exact Int.le_trans h (Y i (by omega) ir)
  · rename_i h
    refine ⟨by omega,yr,fun i li ir => ?_⟩
    by_cases t : a≤i
    · exact Y i t ir
    · exact Int.le_trans (Int.le_of_lt (Int.lt_of_not_ge h)) (X i li (by omega))

def next (v : Nat → Int) (span : Nat) (row : Vector Nat n) : Vector Nat n :=
  Vector.ofFn fun i => better v (row.get i) (read row (i.val+span) 0)

def levels (v : Nat → Int) (n : Nat) : (k : Nat) → Vector (Vector Nat n) (k+1)
  | 0 => Vector.replicate 1 (Vector.ofFn Fin.val)
  | k+1 =>
    let prior := levels v n k
    prior.push (next v (2^k) prior[k])

theorem rows (v : Nat → Int) (n k j i : Nat) (hk : j≤k) (endp : i+2^j≤n) :
    Attains v i (i+2^j) (read ((levels v n k)[j]'(by omega)) i 0) := by
  have pw := Nat.two_pow_pos j
  have iok : i<n := by omega
  induction k generalizing j i with
  | zero =>
    obtain rfl : j=0 := by omega
    simp [levels,read,iok,Attains]
    intro x lx xr
    have : x=i := by omega
    simp [this]
  | succ k ih =>
    by_cases prev : j≤k
    · simp only [levels,Vector.getElem_push_lt (show j<k+1 by omega)]
      exact ih j i prev endp (Nat.two_pow_pos _) iok
    · obtain rfl : j=k+1 := by omega
      simp only [levels,Vector.getElem_push_eq,read, dite_eq_left iok,next,Vector.getElem_ofFn]
      have two : 2^(k+1)=2^k+2^k := by rw [Nat.pow_succ,Nat.mul_two]
      have one := Nat.two_pow_pos k
      have i2 : i+2^k<n := by omega
      have x := ih k i (by omega) (by omega) one iok
      have y := ih k (i+2^k) (by omega) (by omega) one i2
      rw [show i+2^(k+1)=i+2^k+2^k by omega]
      simpa only [read, dite_eq_left iok, dite_eq_left i2, Vector.get, Fin.val_cast,
        Vector.getElem_toArray] using cover x y (by omega) (by omega) (by omega)

structure Table (n : Nat) where
  height : Nat
  data : Vector (Vector Nat n) (height+1)

def build (v : Nat → Int) (n : Nat) : Table n := ⟨n.log2,levels v n n.log2⟩

def query (v : Nat → Int) (t : Table n) (l r : Nat) :=
  let width := r-l
  let j := width.log2
  if ok : j<t.height+1 then
    let row := t.data[j]
    better v (read row l 0) (read row (r-2^j) 0)
  else 0

theorem query_correct (v : Nat → Int) (n l r : Nat) (nonempty : l<r) (valid : r≤n) :
    Attains v l r (query v (build v n) l r) := by
  let h := (r-l).log2
  let p := 2^h
  have pos : r-l≠0 := by omega
  have npos : n≠0 := by omega
  have small : p≤r-l := Nat.log2_self_le pos
  have jle : h≤n.log2 := (Nat.le_log2 npos).mpr (by omega)
  have large : r-l<p+p := by
    have w := Nat.lt_log2_self (n:=r-l)
    simpa [p,h,Nat.pow_succ,Nat.mul_two] using w
  have x := rows v n n.log2 h l jle (by change l+p≤n; omega)
  have y := rows v n n.log2 h (r-p) jle (by change r-p+p≤n; omega)
  have eq : r-p+2^h=r := by change r-p+p=r;omega
  rw [eq] at y
  have both := cover x y (by omega) (by change l+p≤r;omega) (by change r-p≤l+p;omega)
  have hj : h < n.log2+1 := by omega
  simpa [query, build, h, p, show (r-l).log2 < n.log2+1 from hj] using both

end UndirectedSSSP.RangeMin
