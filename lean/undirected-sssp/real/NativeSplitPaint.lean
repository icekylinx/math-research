import NativeSplitRegisters

/-! Rebuild the registers of a physically divided dyadic piece. The
sequential scan touches exactly its member handles, reinstalls their
piece pointer and records a true attained minimum from the raw prices. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitPaint

open NativeSplitRegisters (Price State put)
open NativeSplitPieces (Piece)
local instance (p : Piece) (x : Nat) : Decidable (p.Has x) := by unfold Piece.Has;infer_instance

structure Result (n : Nat) where
  member : Vector (Fin n) n
  winner : Fin n
  reads : Nat

def paint (prices : Vector Price n) (tag : Fin n) (start : Nat) (length : Nat) (valid : start+length≤n)
    (reg : Vector (Fin n) n) (best : Fin n) : Result n :=
  match length with
  | 0 => ⟨reg,best,0⟩
  | k+1 =>
    let i : Fin n := ⟨start,by omega⟩
    let one := if prices.get i≤prices.get best then i else best
    let tail := paint prices tag (start+1) k (by omega) (put reg i tag) one
    {tail with reads:=tail.reads+1}

structure Filled (prices : Vector Price n) (tag : Fin n) (start length : Nat) (reg : Vector (Fin n) n)
    (best : Fin n) (out : Result n) : Prop where
  touched : ∀x : Fin n,out.member.get x=if start≤x.val ∧ x.val<start+length then tag else reg.get x
  attains : out.winner=best ∨ start≤out.winner.val ∧ out.winner.val<start+length
  seed : prices.get out.winner≤prices.get best
  minimal : ∀ x : Fin n,start≤x.val → x.val<start+length → prices.get out.winner≤prices.get x
  measured : out.reads=length

theorem filled (prices : Vector Price n) (tag : Fin n) (start length : Nat) (valid : start+length≤n)
    (reg : Vector (Fin n) n) (best : Fin n) :
    Filled prices tag start length reg best (paint prices tag start length valid reg best) := by
  induction length generalizing start reg best with
  | zero => exact ⟨by simp [paint],.inl rfl,le_rfl,by intro x lo hi;omega,rfl⟩
  | succ h ih =>
    let i : Fin n := ⟨start,by omega⟩
    let one := if prices.get i≤prices.get best then i else best
    have min1 : prices.get one≤prices.get i ∧ prices.get one≤prices.get best := by
      dsimp [one];split
      · exact ⟨le_rfl,by assumption⟩
      · exact ⟨le_of_not_ge (by assumption),le_rfl⟩
    let tail := paint prices tag (start+1) h (by omega) (put reg i tag) one
    have done := ih (start+1) (by omega) (put reg i tag) one
    change Filled prices tag (start+1) h (put reg i tag) one tail at done
    change Filled prices tag start (h+1) reg best {tail with reads:=tail.reads+1}
    refine ⟨?_,?_,done.seed.trans min1.2,?_,by rw [done.measured]⟩
    · intro x
      change tail.member.get x=_
      rw [done.touched,NativeSplitRegisters.at_put]
      by_cases first : x.val=start
      · have at_: i=x := Fin.ext first.symm
        simp [at_,first]
      · have different : i≠x := fun eq => first (congrArg Fin.val eq.symm)
        simp only [different,↓reduceIte]
        split <;> split <;> first | rfl | omega
    · rcases done.attains with stored|later
      · rw [stored]
        dsimp [one]
        split
        · exact .inr ⟨le_rfl,by dsimp [i];omega⟩
        · exact .inl rfl
      · change _=best ∨ start≤tail.winner.val ∧ tail.winner.val<start+(h+1)
        exact .inr ⟨by omega,by omega⟩
    · intro x lo hi
      by_cases at_ : x.val=start
      · have eq : x=i := Fin.ext at_
        exact eq ▸ done.seed.trans min1.1
      · exact done.minimal x (by omega) (by omega)

def first (p : Piece) (cap : p.stop≤n) : Fin n :=
  ⟨p.start,by have := Nat.two_pow_pos p.height;unfold Piece.stop Piece.size at cap;omega⟩

def install (p : Piece) (cap : p.stop≤n) (s : State n) : State n × Nat :=
  let root := first p cap
  let run := paint s.price root p.start p.size cap s.member root
  ({s with member:=run.member,pieceMin:=put s.pieceMin root run.winner},run.reads)

theorem installed (p : Piece) (cap : p.stop≤n) (s : State n) :
    let f := first p cap
    let out := install p cap s
    out.2=p.size ∧ out.1.price=s.price ∧ out.1.interval=s.interval ∧ out.1.intervalMin=s.intervalMin ∧
      (∀ x : Fin n,out.1.member.get x=if p.Has x.val then f else s.member.get x) ∧
      p.Has (out.1.pieceMin.get f).val ∧
      (∀ x : Fin n,p.Has x.val → s.price.get (out.1.pieceMin.get f)≤s.price.get x) ∧
      (∀ q,q≠f → out.1.pieceMin.get q=s.pieceMin.get q) := by
  let f := first p cap
  let out := paint s.price f p.start p.size cap s.member f
  have h := filled s.price f p.start p.size cap s.member f
  have ptr : (install p cap s).1.pieceMin.get f=out.winner := by
    change (put s.pieceMin f out.winner).get f=_
    simp
  refine ⟨h.measured,rfl,rfl,rfl,h.touched,?_,?_,?_⟩
  · rw [ptr]
    rcases h.attains with same|within
    · change out.winner=f at same
      rw [same]
      have pos := Nat.two_pow_pos p.height
      exact ⟨le_rfl,by change p.start<p.start+2^p.height;omega⟩
    · exact within
  · intro x has;rw [ptr];exact h.minimal x has.1 has.2
  · intro q notTag
    change (put s.pieceMin f out.winner).get q=_
    have diff : f≠q := Ne.symm notTag
    simp [diff]

end UndirectedSSSP.NativeSplitPaint
