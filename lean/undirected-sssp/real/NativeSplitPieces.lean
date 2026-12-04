import NativeClockGaps

/-! The base interval representation for split--findmin. Both sides of
a split use maximal contained dyadic pieces. A right-to-left traversal
prepends to an accumulator, allocating one cell per emitted piece. Only
the two paths containing query boundaries can descend at any level. -/

namespace UndirectedSSSP.NativeSplitPieces

structure Piece where
  start : Nat
  height : Nat
  deriving DecidableEq, Repr

def Piece.size (p : Piece) := 2^p.height
def Piece.stop (p : Piece) := p.start+p.size
def Piece.Has (p : Piece) (x : Nat) := p.start≤x ∧ x<p.stop

def isInside (x a b : Nat) := decide (a<x ∧ x<b)
def cuts (a b lo hi : Nat) := (isInside lo a b).toNat+(isInside hi a b).toNat

structure Pass where
  pieces : List Piece
  probes : Nat
  deriving Repr

/-- Descend exactly at partial intersections. A contained piece is emitted
as a single pointer to its start and height. -/
def scan (lo hi : Nat) (a : Nat) (h : Nat) (acc : Pass) : Pass :=
  if hi≤a ∨ a+2^h≤lo then ⟨acc.pieces,acc.probes+1⟩ else
  if lo≤a ∧ a+2^h≤hi then ⟨⟨a,h⟩::acc.pieces,acc.probes+1⟩ else
  match h with
  | 0 => ⟨acc.pieces,acc.probes+1⟩
  | d+1 =>
    let right := scan lo hi (a+2^d) d ⟨acc.pieces,acc.probes+1⟩
    scan lo hi a d right

def cover (lo hi : Nat) (p : Piece) := scan lo hi p.start p.height ⟨[],0⟩

private theorem accumulate (lo hi a h : Nat) (acc : Pass) :
    (scan lo hi a h acc).pieces=(cover lo hi ⟨a,h⟩).pieces++acc.pieces ∧
      (scan lo hi a h acc).probes=(cover lo hi ⟨a,h⟩).probes+acc.probes := by
  induction h generalizing a acc with
  | zero => simp only [cover,scan]; split <;> (try split) <;> simp [Nat.add_comm]
  | succ h ih =>
    rw [scan,cover,scan]
    split
    · simp [Nat.add_comm]
    split
    · simp [Nat.add_comm]
    · have x := ih (a+2^h) ⟨acc.pieces,acc.probes+1⟩
      have y := ih a (scan lo hi (a+2^h) h ⟨acc.pieces,acc.probes+1⟩)
      have u := ih (a+2^h) ⟨[],0+1⟩
      have v := ih a (scan lo hi (a+2^h) h ⟨[],0+1⟩)
      constructor
      · rw [y.1,v.1,x.1,u.1,List.append_nil,List.append_assoc]
      · rw [y.2,v.2,x.2,u.2]
        simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem children (lo hi a h : Nat) (touch : ¬(hi≤a ∨ a+2^(h+1)≤lo))
    (partial_ : ¬(lo≤a ∧ a+2^(h+1)≤hi)) :
    let whole := cover lo hi ⟨a,h+1⟩
    let l := cover lo hi ⟨a,h⟩
    let r := cover lo hi ⟨a+2^h,h⟩
    whole.pieces=l.pieces++r.pieces ∧ whole.probes=l.probes+r.probes+1 := by
  change (scan lo hi a (h+1) ⟨[],0⟩).pieces=_ ∧ (scan lo hi a (h+1) ⟨[],0⟩).probes=_
  rw [scan,ite_eq_right touch,ite_eq_right partial_]
  have x := accumulate lo hi (a+2^h) h ⟨[],1⟩
  have y := accumulate lo hi a h (scan lo hi (a+2^h) h ⟨[],1⟩)
  constructor
  · rw [y.1,x.1,List.append_nil]
  · rw [y.2,x.2]
    simp [Nat.add_assoc]

private theorem inside_split (x a b e : Nat) (middle : a≤b ∧ b≤e) :
    (isInside x a b).toNat+(isInside x b e).toNat≤(isInside x a e).toNat := by
  rcases lt_trichotomy x b with left|same|right
  · have high : x<e := left.trans_le middle.2
    simp [isInside,left,high,not_lt.mpr left.le]
  · subst b;simp [isInside]
  · have low : a<x := middle.1.trans_lt right
    simp [isInside,right,low,not_lt.mpr right.le]

private theorem proper (lo hi a e : Nat) (touch : ¬(hi≤a ∨ e≤lo))
    (partial_ : ¬(lo≤a ∧ e≤hi)) : 1≤cuts a e lo hi := by
  unfold cuts isInside
  by_cases left : a<lo ∧ lo<e
  · simp [left]
  · have right : a<hi ∧ hi<e := by omega
    simp [right]

theorem probes (lo hi : Nat) (p : Piece) :
    (cover lo hi p).probes≤1+2*p.height*cuts p.start p.stop lo hi ∧
      (cover lo hi p).pieces.length≤(cover lo hi p).probes := by
  obtain ⟨a,h⟩ := p
  induction h generalizing a with
  | zero => simp only [cover,scan];split <;> (try split) <;> simp
  | succ h ih =>
    by_cases miss : hi≤a ∨ a+2^(h+1)≤lo
    · simp [cover,scan,miss]
    by_cases full : lo≤a ∧ a+2^(h+1)≤hi
    · simp [cover,scan,miss,full]
    obtain ⟨out,count⟩ := children lo hi a h miss full
    have lower := ih a
    have upper := ih (a+2^h)
    let b := a+2^h
    let e := b+2^h
    have ends : a+2^(h+1)=e := by dsimp [b,e];rw [pow_succ];omega
    have mid : a≤b ∧ b≤e := by dsimp [b,e];omega
    have first := inside_split lo a b e mid
    have last := inside_split hi a b e mid
    have total : cuts a b lo hi+cuts b e lo hi≤cuts a e lo hi := by dsimp [cuts];omega
    have p := proper lo hi a _ miss full
    rw [ends] at p
    change (cover lo hi ⟨a,h⟩).probes≤1+2*h*cuts a b lo hi ∧ _ at lower
    change (cover lo hi ⟨b,h⟩).probes≤1+2*h*cuts b e lo hi ∧ _ at upper
    simp only [Piece.stop,Piece.size,ends,count,out,List.length_append]
    constructor
    · have work := Nat.mul_le_mul_left (2*h) total
      rw [Nat.mul_add] at work
      dsimp [b] at upper
      nlinarith [lower.1,upper.1]
    · dsimp [b] at upper;omega

/-- At most two root-to-boundary paths are visited, even when the global
query interval strictly contains or misses the entire stored piece. -/
theorem logarithmic (lo hi : Nat) (p : Piece) : (cover lo hi p).probes≤1+4*p.height := by
  have bound := (probes lo hi p).1
  have small : cuts p.start p.stop lo hi≤2 := by
    unfold cuts
    cases isInside lo p.start p.stop <;> cases isInside hi p.start p.stop <;> decide
  nlinarith [Nat.mul_le_mul_left (2*p.height) small]

/-- Every active register corresponds to a contained interval of the
current dyadic root. Distinct output registers cover disjoint leaves. -/
theorem partition (lo hi : Nat) (p : Piece) :
    (∀ q∈(cover lo hi p).pieces, p.start≤q.start ∧ q.stop≤p.stop ∧ lo≤q.start ∧ q.stop≤hi ∧ q.height≤p.height) ∧
    (∀ x,p.Has x → lo≤x → x<hi → ∃ q∈(cover lo hi p).pieces,q.Has x) ∧
    (cover lo hi p).pieces.Pairwise (fun a b => a.stop≤b.start) := by
  obtain ⟨a,h⟩ := p
  induction h generalizing a with
  | zero =>
    simp only [cover,scan,pow_zero,Piece.Has,Piece.stop,Piece.size]
    split
    · simp_all;omega
    split
    · simp_all
    · simp_all;omega
  | succ h ih =>
    by_cases miss : hi≤a ∨ a+2^(h+1)≤lo
    · simp [cover,scan,miss,Piece.Has,Piece.stop,Piece.size]
      omega
    by_cases full : lo≤a ∧ a+2^(h+1)≤hi
    · simp [cover,scan,miss,full,Piece.Has,Piece.stop,Piece.size]
      exact fun _ lo hi _ _ => ⟨lo,hi⟩
    obtain ⟨out,_⟩ := children lo hi a h miss full
    obtain ⟨ls,lc,lp⟩ := ih a
    obtain ⟨rs,rc,rp⟩ := ih (a+2^h)
    rw [out]
    simp only [List.mem_append,List.pairwise_append]
    have ends : a+2^h+2^h=a+2^(h+1) := by rw [pow_succ];omega
    refine ⟨?_,?_,lp,rp,?_⟩
    · intro q mem
      rcases mem with left|right
      · have z := ls q left
        simp only [Piece.stop,Piece.size] at z ⊢
        omega
      · have z := rs q right
        simp only [Piece.stop,Piece.size] at z ⊢
        omega
    · intro x has low high
      change a≤x ∧ x<a+2^(h+1) at has
      by_cases left : x<a+2^h
      · obtain ⟨q,mem,yes⟩ := lc x ⟨has.1,left⟩ low high
        exact ⟨q,.inl mem,yes⟩
      · obtain ⟨q,mem,yes⟩ := rc x ⟨by change a+2^h≤x;omega,by change x<a+2^h+2^h;omega⟩ low high
        exact ⟨q,.inr mem,yes⟩
    · intro q ql r rr
      exact (ls q ql).2.1.trans (rs r rr).1

end UndirectedSSSP.NativeSplitPieces
