import SignBlocks

/-! Two-level Euler range minima. The final physical block may be short.
Only blocks strictly between the two endpoint blocks can enter a macro query. -/
namespace UndirectedSSSP.EulerRMQ
open RangeMin SignBlocks

def chunks (n s : Nat) := n/s+1
def origin (s j : Nat) := j*s

def codes (v : Nat → Int) (n s : Nat) : Vector Nat (chunks n s) :=
  Vector.ofFn fun i => pack v (origin s i.val) s

def micro (book : Universe s) (c : Vector Nat (chunks n s)) (j l r : Nat) :=
  origin s j + lookup book (RangeMin.read c j 0) l r

theorem inside (v : Nat → Int) (n s j l r : Nat) (unit : UnitSteps v n)
    (jok : j<chunks n s) (lr : l≤r) (rs : r≤s) (valid : origin s j+r<n) :
    Attains v (origin s j+l) (origin s j+r+1)
      (micro (shapes s) (codes v n s) j l r) := by
  simpa [micro,RangeMin.read,jok,codes] using block v n (origin s j) s l r unit lr rs valid

def minima (book : Universe s) (c : Vector Nat (chunks n s)) : Vector Nat (chunks n s) :=
  Vector.ofFn fun j => micro book c j.val 0 (s-1)

def score (v : Nat → Int) (vmin : Vector Nat (chunks n s)) (i : Nat) : Int :=
  v (RangeMin.read vmin i 0)

structure Index (n s : Nat) where
  book : Universe s
  digits : Vector Nat (chunks n s)
  positions : Vector Nat (chunks n s)
  ranges : Table (chunks n s)

def build (v : Nat → Int) (n s : Nat) : Index n s :=
  let book := shapes s
  let c := codes v n s
  let pos := minima book c
  ⟨book,c,pos,RangeMin.build (score v pos) (chunks n s)⟩

def middle (v : Nat → Int) (t : Index n s) (a b : Nat) :=
  RangeMin.read t.positions (RangeMin.query (score v t.positions) t.ranges a b) 0

theorem full (v : Nat → Int) (n s j : Nat) (unit : UnitSteps v n) (sp : 0<s)
    (jok : j<chunks n s) (valid : origin s (j+1)≤n) :
    Attains v (origin s j) (origin s (j+1))
      (RangeMin.read (build v n s).positions j 0) := by
  have endp : origin s (j+1)=origin s j+s := by simp [origin,Nat.succ_mul]
  have z := inside v n s j 0 (s-1) unit jok (by omega) (by omega) (by omega)
  simpa [build,RangeMin.read,jok,minima,endp,show origin s j+(s-1)+1=origin s j+s by omega] using z

theorem ascending (s : Nat) {a b : Nat} (h : a≤b) : origin s a≤origin s b := Nat.mul_le_mul_right _ h

theorem limits (s x : Nat) (sp : 0<s) :
    origin s (x/s)≤x ∧ x<origin s (x/s+1) ∧ origin s (x/s)+x%s=x := by
  have eq : origin s (x/s)+x%s=x := by simpa [origin,Nat.mul_comm] using Nat.div_add_mod x s
  have mod := Nat.mod_lt x sp
  simp only [origin,Nat.succ_mul] at *
  omega

theorem central (v : Nat → Int) (n s a b : Nat) (unit : UnitSteps v n) (sp : 0<s)
    (ab : a<b) (bok : b≤chunks n s) (valid : origin s b≤n) :
    Attains v (origin s a) (origin s b) (middle v (build v n s) a b) := by
  let t := build v n s
  let w := score v t.positions
  let j := RangeMin.query w t.ranges a b
  have best : Attains w a b j := RangeMin.query_correct w _ a b ab bok
  obtain ⟨aj,jb,opt⟩ := best
  have ⟨lo,hi,X⟩ := full v n s j unit sp (by omega) (Nat.le_trans (ascending s (by omega : j+1≤b)) valid)
  refine ⟨Nat.le_trans (ascending s aj) lo,Nat.lt_of_lt_of_le hi (ascending s (by omega)),fun i li ir => ?_⟩
  let q := i/s
  have ⟨first,last,_⟩ := limits s i sp
  have qlo : a≤q := (Nat.le_div_iff_mul_le sp).mpr li
  have qhi : q<b := (Nat.div_lt_iff_lt_mul sp).mpr ir
  have Y := (full v n s q unit sp (by omega) (Nat.le_trans (ascending s (by omega : q+1≤b)) valid)).2.2 i first last
  exact Int.le_trans (opt q qlo qhi) Y

def query (v : Nat → Int) (t : Index n s) (l r : Nat) :=
  let a := l/s
  let b := r/s
  if a=b then micro t.book t.digits a (l%s) (r%s) else
    let x := micro t.book t.digits a (l%s) (s-1)
    let y := micro t.book t.digits b 0 (r%s)
    if a+1<b then better v x (better v (middle v t (a+1) b) y) else better v x y

theorem correct (v : Nat → Int) (n s l r : Nat) (unit : UnitSteps v n) (sp : 0<s)
    (lr : l≤r) (rn : r<n) : Attains v l (r+1) (query v (build v n s) l r) := by
  let a := l/s
  let b := r/s
  have leab : a≤b := (Nat.le_div_iff_mul_le sp).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) lr)
  have bvalid : b<chunks n s := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le sp).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.le_of_lt rn)))
  obtain ⟨al,la,el⟩ := limits s l sp
  obtain ⟨br,rb,er⟩ := limits s r sp
  change origin s a+l%s=l at el
  change origin s b+r%s=r at er
  have ml := Nat.mod_lt l sp
  have mr := Nat.mod_lt r sp
  unfold query
  by_cases same : a=b
  · have eq : l/s=r/s := same
    rw [if_pos eq]
    rw [←same] at er
    have Q := inside v n s a (l%s) (r%s) unit (by omega) (by omega) (by omega) (by omega)
    rwa [el,er] at Q
  · rw [if_neg (show l/s≠r/s from same)]
    have up : origin s (a+1)≤origin s b := ascending s (by omega)
    have step : origin s (a+1)=origin s a+s := by simp [origin,Nat.succ_mul]
    have endp : origin s a+(s-1)+1=origin s (a+1) := by omega
    have left := inside v n s a (l%s) (s-1) unit (by omega) (by omega) (by omega) (by omega)
    have right := inside v n s b 0 (r%s) unit bvalid (by omega) (by omega) (by omega)
    rw [el,endp] at left
    rw [Nat.add_zero,er] at right
    by_cases sep : a+1<b
    · rw [if_pos (show l/s+1<r/s from sep)]
      have mid := central v n s (a+1) b unit sp sep (Nat.le_of_lt bvalid) (by omega)
      exact cover left (cover mid right up (by omega) (by omega)) (by omega) (by omega) (by omega)
    · rw [if_neg (show ¬l/s+1<r/s from sep)]
      have eq : a+1=b := by omega
      rw [eq] at left
      exact cover left right (by omega) (by omega) (by omega)

end UndirectedSSSP.EulerRMQ
