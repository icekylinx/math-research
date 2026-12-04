import NativeSplitBank

/-! Charge each genuinely detached upper proxy and the one recursively
touched block. The potential is the sum of the actual base pools, and
each non-bottom level charges its upper tape linearly in physical slots. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitBankLedger

open scoped BigOperators
open NativeSplitRegisters (Price put)
open NativeSplitBlocks (Index Block Slot inner outer embed block slot next)
open NativeSplitBank (Bank Layer cut lower fence fill query queryLimit)

def credit : (k h : Nat) → Bank k h → Nat
  | 0,_,p => NativeSplitService.credit p
  | k+1,h,p => NativeSplitService.credit p.upper+∑ b : Block h,credit k (inner h) (p.lower.get b)

private theorem balance (f : A → Nat) (v : Vector A n) (b : Fin n) (a : A) :
    (∑j : Fin n,f ((put v b a).get j))+f (v.get b)=(∑ j : Fin n,f (v.get j))+f a := by
  let F (j : Fin n) := f ((put v b a).get j)
  let G (j : Fin n) := f (v.get j)
  have w := Finset.sum_congr (s₁:=Finset.univ.erase b) (s₂:=Finset.univ.erase b) rfl (f:=F) (g:=G)
    (fun j m => by have neq := Ne.symm (Finset.mem_erase.mp m).1;simp [F,G,neq])
  have e : F b=f a := by simp [F]
  have old := Finset.sum_erase_add (s:=Finset.univ) G (Finset.mem_univ b)
  have fresh := Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ b)
  change (∑j,F j)+G b=(∑j,G j)+f a
  calc
    _ = ((Finset.univ.erase b).sum F+F b)+G b := congrArg (· + G b) fresh.symm
    _ = ((Finset.univ.erase b).sum G+G b)+f a := by rw [w,e];omega
    _ = _ := congrArg (· + f a) old

theorem fence_paid (p : NativeSplitService.Pool h) (b : Index h) :
    (fence p b).work+NativeSplitService.credit (fence p b).state≤2+NativeSplitService.credit p := by
  have first := NativeSplitService.cut_paid p b
  cases seq : next b with
  | none => simp only [fence,seq];omega
  | some j =>
    have second := NativeSplitService.cut_paid (NativeSplitService.cut p b).state j
    simp only [fence,seq];omega

theorem lower_credit (k h : Nat) (p : Bank k h) (i : Index h) (v : ℝ) :
    credit k h (lower k h p i v).state=credit k h p := by
  induction k generalizing h with
  | zero => exact NativeSplitService.lower_credit p i v
  | succ k ih =>
    let b := block i
    let child := lower k (inner h) (p.lower.get b) (slot i) v
    have unchanged := ih (inner h) (p.lower.get b) (slot i)
    have shifted := balance (credit k (inner h)) p.lower b child.state
    change credit k (inner h) child.state=credit k (inner h) (p.lower.get b) at unchanged
    rw [unchanged] at shifted
    let up := if p.broken.get b then p.upper else NativeSplitService.lower p.upper b v
    have top_ : NativeSplitService.credit up=NativeSplitService.credit p.upper := by
      dsimp [up];split <;> rfl
    change NativeSplitService.credit up+_ = NativeSplitService.credit p.upper+_
    rw [top_]
    exact congrArg _ (Nat.add_right_cancel shifted)

private theorem join_cost {wp ap bp wc ac bc sa sb k : Nat}
    (up : wp+ap≤2+bp) (sub : wc+ac≤1+3*k+bc) (adj : sa+bc=sb+ac) :
    1+wp+wc+(ap+sa)≤1+3*(k+1)+(bp+sb) := by omega

theorem cut_paid (k h : Nat) (p : Bank k h) (i : Index h) :
    (cut k h p i).work+credit k h (cut k h p i).state≤1+3*k+credit k h p := by
  induction k generalizing h with
  | zero => exact NativeSplitService.cut_paid p i
  | succ k ih =>
    let b := block i
    let j := slot i
    let child := cut k (inner h) (p.lower.get b) j
    by_cases edge : j.val=0
    · have cost := NativeSplitService.cut_paid p.upper b
      simp only [cut,show (slot i).val=0 from edge,↓reduceIte,credit]
      dsimp only [b] at cost
      omega
    · let parent := if p.broken.get b then ⟨p.upper,0⟩ else fence p.upper b
      have top_ : parent.work+NativeSplitService.credit parent.state≤2+NativeSplitService.credit p.upper := by
        dsimp only [parent]
        split
        · dsimp only;omega
        · exact fence_paid p.upper b
      have bottom := ih (inner h) (p.lower.get b) j
      change child.work+credit k (inner h) child.state≤1+3*k+credit k (inner h) (p.lower.get b) at bottom
      have shifted := balance (credit k (inner h)) p.lower b child.state
      simp only [cut,show ¬(slot i).val=0 from edge,↓reduceIte,credit]
      change 1+parent.work+child.work+(NativeSplitService.credit parent.state+
        (∑ t : Block h,credit k (inner h) ((put p.lower b child.state).get t)))≤
        1+3*(k+1)+(NativeSplitService.credit p.upper+∑ t : Block h,credit k (inner h) (p.lower.get t))
      exact join_cost top_ bottom shifted

def budget : Nat → Nat → Nat
  | 0,h => 2^h*(10+33*h)
  | k+1,h => 2^(outer h)*(10+33*outer h)+2^(outer h)*budget k (inner h)

theorem stored (k h : Nat) (v : Vector Price (2^h)) : credit k h (fill k h v).bank=budget k h := by
  induction k generalizing h with
  | zero => exact NativeSplitService.initial_credit h v
  | succ k ih =>
    let children := Vector.ofFn fun b : Block h =>
      fill k (inner h) (Vector.ofFn fun i : Slot h => v.get (embed b i))
    have init (b : Block h) : credit k (inner h) ((children.map NativeSplitBank.Built.bank).get b)=budget k (inner h) := by
      change credit k (inner h) (children.map NativeSplitBank.Built.bank)[b.val]=_
      simp only [children,Vector.getElem_map,Vector.getElem_ofFn]
      exact ih _ _
    change NativeSplitService.credit (NativeSplitService.initial _ (children.map NativeSplitBank.Built.best))+
      (∑b,credit k (inner h) ((children.map NativeSplitBank.Built.bank).get b))=_
    rw [NativeSplitService.initial_credit]
    simp only [init,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl

theorem linear_upper (h : Nat) : 2^(outer h)*(10+33*outer h)≤43*2^h := by
  have slots := NativeSplitBlocks.factor h
  have exponent : outer h≤2^(inner h) := (Nat.sub_le ..).trans (NativeSplitBlocks.capacity h)
  have positive : 1≤2^(inner h) := Nat.two_pow_pos _
  calc
    _ ≤ 2^(outer h)*(43*2^(inner h)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [←slots];ring

theorem budget_bound (k h : Nat) : budget k h≤2^h*(43*k+10+33*NativeSplitBlocks.depth k h) := by
  induction k generalizing h with
  | zero => simp [budget,NativeSplitBlocks.depth]
  | succ k ih =>
    have below := Nat.mul_le_mul_left (2^(outer h)) (ih (inner h))
    have top_ := linear_upper h
    simp only [budget,NativeSplitBlocks.depth]
    apply (Nat.add_le_add top_ below).trans
    rw [←Nat.mul_assoc,NativeSplitBlocks.factor]
    exact le_of_eq (by ring)

end UndirectedSSSP.NativeSplitBankLedger
