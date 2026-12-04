import NativeSplitRuns

/-! Measured initialization of the actual blocked array. Each base
level shares the output of its single physical winner scan between the
stored tape and its work counter. Higher levels materialize each block
once and pass its cached minimum directly to the upper tape. -/
noncomputable section
namespace UndirectedSSSP.NativeSplitSetup

open scoped BigOperators
open NativeSplitBlocks (Index Block Slot inner outer embed)
open NativeSplitRegisters (Price)
open NativeSplitBank (Built fill)
open NativeSplitService (Run Pool)
open NativeSplitBase (origin top blank)

def base (h : Nat) (values : Vector Price (2^h)) : Run (Built 0 h) :=
  let cap : (top h).stop≤2^h := by simp [top,NativeSplitPieces.Piece.stop,NativeSplitPieces.Piece.size]
  let scan := NativeSplitPaint.install (top h) cap (blank h values)
  let reg := {scan.1 with intervalMin:=scan.1.pieceMin}
  let tape : NativeSplitBase.Tape h :=
    ⟨⟨reg,Vector.replicate (2^h) h⟩,Vector.replicate (2^h) (2^h)⟩
  let p : Pool h := ⟨tape,Vector.replicate (2^h) false,NativeSplitCorrect.first_state h values⟩
  ⟨⟨p,(NativeSplitService.find p (origin h)).2⟩,7*2^h+scan.2+1⟩

theorem base_exact (h : Nat) (values : Vector Price (2^h)) :
    (base h values).state=fill 0 h values ∧ (base h values).work=8*2^h+1 := by
  refine ⟨rfl,?_⟩
  have cap : (top h).stop≤2^h := by simp [top,NativeSplitPieces.Piece.stop,NativeSplitPieces.Piece.size]
  have reads := (NativeSplitPaint.installed (top h) cap (blank h values)).1
  change 7*2^h+(NativeSplitPaint.install (top h) cap (blank h values)).2+1=_
  rw [reads];change 7*2^h+2^h+1=_;omega

def build : (k h : Nat) → Vector Price (2^h) → Run (Built k h)
  | 0,h,v => base h v
  | k+1,h,v =>
    let children := Vector.ofFn fun b : Block h => build k (inner h) (Vector.ofFn fun s : Slot h => v.get (embed b s))
    let top_ := base (outer h) (children.map fun q => q.state.best)
    let parent : Built (k+1) h :=
      ⟨⟨top_.state.bank,children.map (fun q => q.state.bank),Vector.replicate (2^(outer h)) false⟩,top_.state.best⟩
    ⟨parent,(∑ b : Block h,(children.get b).work)+2^h+3*2^(outer h)+top_.work⟩

theorem measured (k h : Nat) (v : Vector Price (2^h)) :
    (build k h v).state=fill k h v ∧ (build k h v).work≤(13*k+9)*2^h := by
  induction k generalizing h with
  | zero => exact ⟨(base_exact ..).1,by have e := (base_exact h v).2;have := Nat.two_pow_pos h;change (base h v).work≤9*2^h;omega⟩
  | succ k ih =>
    let values (b : Block h) := Vector.ofFn fun s : Slot h => v.get (embed b s)
    let children := Vector.ofFn fun b : Block h => build k (inner h) (values b)
    let stored := Vector.ofFn fun b : Block h => fill k (inner h) (values b)
    let root := base (outer h) (children.map fun q => q.state.best)
    have lo (b : Block h) : (children.get b).state=stored.get b := by
      change children[b.val].state=stored[b.val]
      simp only [children,stored,Vector.getElem_ofFn];exact (ih _ _).1
    have fee (b : Block h) : (children.get b).work≤(13*k+9)*2^(inner h) := by
      change children[b.val].work≤_;simp only [children,Vector.getElem_ofFn];exact (ih _ _).2
    have prices : children.map (fun q => q.state.best)=stored.map Built.best := by
      apply Vector.ext;intro i bound;simp only [Vector.getElem_map]
      exact congrArg Built.best (lo ⟨i,bound⟩)
    have banks : children.map (fun q => q.state.bank)=stored.map Built.bank := by
      apply Vector.ext;intro i bound;simp only [Vector.getElem_map]
      exact congrArg Built.bank (lo ⟨i,bound⟩)
    have top_ := base_exact (outer h) (children.map fun q => q.state.best)
    constructor
    · change (⟨⟨root.state.bank,children.map (fun q => q.state.bank),_⟩,root.state.best⟩ : Built (k+1) h)=_
      rw [banks,show root.state=_ from top_.1,prices];rfl
    · have subtotal := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => fee b)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at subtotal
      have actual : 2^(outer h)*((13*k+9)*2^(inner h))=(13*k+9)*2^h := by
        rw [←NativeSplitBlocks.factor h];ring
      change (∑b : Block h,(children.get b).work)≤2^(outer h)*((13*k+9)*2^(inner h)) at subtotal
      rw [actual] at subtotal
      have few : 2^(outer h)≤2^h := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      have pos := Nat.two_pow_pos h
      change (∑b : Block h,(children.get b).work)+2^h+3*2^(outer h)+root.work≤_
      rw [show root.work=_ from top_.2]
      rw [show (13*(k+1)+9)*2^h=(13*k+9)*2^h+13*2^h by ring]
      omega

/-- The genuine fill cost and every subsequent operation fit the same
four-iterated-log bound for an arbitrary nonempty physical input. -/
theorem total (v : Vector Price n) (pos : 0<n) (ops : List (NativeSplitRuns.Command (Accounting.bits n))) :
    let h := Accounting.bits n
    let init := build 3 h (NativeSplitRuns.padded v)
    init.work+(NativeSplitRuns.run 3 h init.state.bank ops).work≤79*ops.length+440*(n*Accounting.L n) := by
  let h := Accounting.bits n
  let init := build 3 h (NativeSplitRuns.padded v)
  have exact_ := measured 3 h (NativeSplitRuns.padded v)
  have run := NativeSplitRuns.fourth v pos ops
  have pow_ : 2^h≤2*n := by
    change 2^(n.log2+1)≤2*n;rw [Nat.pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_left 2 (Nat.log2_self_le pos.ne')
  have room : n≤n*Accounting.L n := by simpa [Accounting.L] using Nat.mul_le_mul_left n (Accounting.iter_pos 4 n)
  change init.work+(NativeSplitRuns.run 3 h init.state.bank ops).work≤_
  rw [show init.state=_ from exact_.1]
  have initFee : init.work≤48*2^h := exact_.2
  change (NativeSplitRuns.run 3 h (fill 3 h (NativeSplitRuns.padded v)).bank ops).work≤_ at run
  omega

end UndirectedSSSP.NativeSplitSetup
