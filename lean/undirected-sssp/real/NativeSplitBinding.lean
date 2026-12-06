import NativeSplitSurvivors

/-! A bound interval keeps both its registered piece winners and its
attained overall minimum. Relabeling a disjoint neighbor preserves all
its observable registers. These local facts compose the two-sided split. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitBinding

open NativeSplitPieces (Piece cover)
open NativeSplitBase (Tape subcap top)
open NativeSplitCut (Index)
open NativeSplitPaint (first)
open NativeSplitLayout (Segment Inside Full)
open NativeSplitSurvivors (Named)

abbrev tiles (h lo hi : Nat) := (cover lo hi (top h)).pieces

def Disjoint (a b c d : Nat) := b≤c ∨ d≤a

theorem apart {a b c d : Nat} (dis : Disjoint a b c d) {x : Fin n} (one : Inside a b x) : ¬Inside c d x := by
  intro two
  unfold Inside at one two;rcases dis with f|r <;> omega

structure Range (idx : Index (2^h)) (lo : Fin (2^h)) (hi : Nat) : Prop where
  nonempty : lo.val<hi
  bounded : hi≤2^h
  saved : ∀p,∀m : p∈tiles h lo.val hi,Named idx p (subcap h lo.val hi p m)
  owner : ∀p,∀m : p∈tiles h lo.val hi,idx.regs.interval.get (first p (subcap h lo.val hi p m))=lo
  winner : Inside lo.val hi (idx.regs.intervalMin.get lo)
  minimum : ∀x : Fin (2^h),Inside lo.val hi x → idx.regs.price.get (idx.regs.intervalMin.get lo)≤idx.regs.price.get x

theorem membership {idx : Index (2^h)} {lo hi} (range : Range idx lo hi) (x : Fin (2^h)) (inside : Inside lo.val hi x) :
    idx.regs.group x=lo := by
  obtain ⟨p,m,hit⟩ := (NativeSplitPieces.partition lo.val hi (top h)).2.1 x.val (NativeSplitBase.complete _ x) inside.1 inside.2
  rw [NativeSplitRegisters.State.group,(range.saved p m).members x hit,range.owner p m]

theorem before {s : Tape h} (full : Full s) (ready : NativeSplitRegisters.Ready s.cells.regs)
    {lo hi} (seg : Segment s lo hi) : Range s.cells lo hi := by
  have root := (seg.find lo ⟨le_rfl,seg.nonempty⟩).1
  have win := (ready.2 lo).1
  rw [root] at win
  refine ⟨seg.nonempty,seg.stop,fun _ m => NativeSplitSurvivors.existing full ready seg m,seg.owner,
    (NativeSplitLayout.group_iff full seg _).mp win,?_⟩
  intro x inside
  have best := (ready.2 x).2
  rwa [(seg.find x inside).1] at best

theorem after {s : Tape h} (blocks : ∀x : Fin (2^h),∃lo hi,Range s.cells lo hi ∧ s.ends.get lo=hi ∧ Inside lo.val hi x) :
    Full s ∧ NativeSplitRegisters.Ready s.cells.regs := by
  constructor
  · intro x;obtain ⟨lo,hi,v,cert,at_⟩ := blocks x
    exact ⟨lo,hi,⟨v.nonempty,v.bounded,cert,fun p m => (v.saved p m).members,fun p m => (v.saved p m).height,v.owner⟩,at_⟩
  · constructor
    · intro x;obtain ⟨lo,hi,v,_,at_⟩ := blocks x
      obtain ⟨p,m,hit⟩ := (NativeSplitPieces.partition lo.val hi (top h)).2.1 x.val (NativeSplitBase.complete _ x) at_.1 at_.2
      have good := v.saved p m
      rw [good.members x hit]
      exact ⟨good.members _ good.attained,good.smallest x hit⟩
    · intro x;obtain ⟨lo,hi,v,_,at_⟩ := blocks x
      rw [membership v x at_]
      exact ⟨membership v _ v.winner,v.minimum x at_⟩

def bind (idx : Index (2^h)) (lo : Fin (2^h)) (hi : Nat) : Index (2^h) :=
  {idx with regs:=(NativeSplitIntervals.label idx.regs lo (tiles h lo.val hi) (subcap h lo.val hi)).1}

theorem unchanged (idx : Index (2^h)) (lo : Fin (2^h)) (hi : Nat) {p : Piece} {cap : p.stop≤2^h}
    (saved : Named idx p cap) : Named (bind idx lo hi) p cap := by
  exact ⟨saved.members,saved.height,saved.attained,saved.smallest⟩

private theorem inside_tile {h : Nat} {lo hi : Nat} (q : Piece) (mem : q∈tiles h lo hi) {x : Fin (2^h)}
    (hit : q.Has x.val) : Inside lo hi x := by
  have bounds := (NativeSplitPieces.partition lo hi (top h)).1 q mem
  exact ⟨bounds.2.2.1.trans hit.1,hit.2.trans_le bounds.2.2.2.1⟩

theorem assigned (idx : Index (2^h)) (lo : Fin (2^h)) (hi : Nat) (nonempty : lo.val<hi) (cap : hi≤2^h)
    (named : ∀p,∀m : p∈tiles h lo.val hi,Named idx p (subcap h lo.val hi p m)) :
    Range (bind idx lo hi) lo hi := by
  let sets := tiles h lo.val hi
  let b := subcap h lo.val hi
  let pass := NativeSplitIntervals.fold idx.regs.price idx.regs.pieceMin lo sets b idx.regs.interval lo
  have p := NativeSplitIntervals.folded idx.regs.price idx.regs.pieceMin lo sets b idx.regs.interval lo
  have stored : (bind idx lo hi).regs.intervalMin.get lo=pass.winner := by simp [bind,NativeSplitIntervals.label,pass,sets]
  refine ⟨nonempty,cap,fun q m => unchanged idx lo hi (named q m),p.2.2.2.2.1,?_,?_⟩
  · rw [stored]
    rcases p.2.1 with seed|⟨q,m,found⟩
    · rw [show pass.winner=lo from seed];exact ⟨le_rfl,nonempty⟩
    · rw [show pass.winner=idx.regs.pieceMin.get (first q (b q m)) from found]
      exact inside_tile q m (named q m).attained
  · intro x where_
    obtain ⟨q,m,hit⟩ := (NativeSplitPieces.partition lo.val hi (top h)).2.1 x.val (NativeSplitBase.complete _ x) where_.1 where_.2
    rw [stored]
    exact (p.2.2.2.1 q m).trans ((named q m).smallest x hit)

theorem unrelated {idx : Index (2^h)} {lo hi} (range : Range idx lo hi) (other : Fin (2^h)) (stop : Nat)
    (live : other.val<stop) (away : Disjoint lo.val hi other.val stop) : Range (bind idx other stop) lo hi := by
  let sets := tiles h other.val stop
  let b := subcap h other.val stop
  let pass := NativeSplitIntervals.fold idx.regs.price idx.regs.pieceMin other sets b idx.regs.interval other
  have p := NativeSplitIntervals.folded idx.regs.price idx.regs.pieceMin other sets b idx.regs.interval other
  have diff : other≠lo := by
    intro eq;apply apart away (x:=lo) ⟨le_rfl,range.nonempty⟩;exact eq ▸ (show Inside other.val stop other from ⟨le_rfl,live⟩)
  have win : (bind idx other stop).regs.intervalMin.get lo=idx.regs.intervalMin.get lo := by
    change (NativeSplitRegisters.put idx.regs.intervalMin other pass.winner).get lo=_
    simp [diff]
  refine ⟨range.nonempty,range.bounded,fun q m => unchanged idx other stop (range.saved q m),?_,by rw [win];exact range.winner,?_⟩
  · intro q m
    let tag := first q (subcap h lo.val hi q m)
    have inside : Inside lo.val hi tag := inside_tile q m ⟨le_rfl,Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
    apply (p.2.2.2.2.2 tag ?_).trans (range.owner q m)
    intro j found eq
    apply apart away inside
    exact inside_tile j found ⟨eq.le,by change tag.val<j.start+2^j.height;rw [eq];exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
  · intro x hit;rw [win];exact range.minimum x hit

end UndirectedSSSP.NativeSplitBinding
