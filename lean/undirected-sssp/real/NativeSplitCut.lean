import NativeSplitPaint

/-! A cut touches at most one old dyadic piece. Its two covers are
strictly smaller, disjoint pieces that retain every old member. Installing
all new winner and ownership registers scans at most the size of that
old piece. Every touched leaf loses at least one dyadic height. -/

namespace UndirectedSSSP.NativeSplitCut

open NativeSplitPieces (Piece cover)
open NativeSplitRegisters (State put)
open NativeSplitPaint (first install)

def shards (p : Piece) (splitter : Nat) :=
  (cover p.start splitter p).pieces++(cover splitter p.stop p).pieces

theorem divided (p : Piece) (k : Nat) (internal : p.start<k ∧ k<p.stop) :
    (∀q∈shards p k,p.start≤q.start ∧ q.stop≤p.stop ∧ q.height<p.height) ∧
    (∀x,p.Has x → ∃ q∈shards p k,q.Has x) ∧
    (shards p k).Pairwise (fun a b => a.stop≤b.start) := by
  obtain ⟨left,ls,lt_⟩ := NativeSplitPieces.partition p.start k p
  obtain ⟨right,rs,rt_⟩ := NativeSplitPieces.partition k p.stop p
  simp only [shards,List.mem_append,List.pairwise_append]
  refine ⟨?_,?_,lt_,rt_,?_⟩
  · intro q which
    rcases which with l|r
    · obtain ⟨start,stop,_,cut,height⟩ := left q l
      refine ⟨start,stop,lt_of_le_of_ne height (fun eq => ?_)⟩
      have sizes : q.size=p.size := congrArg (fun h : Nat => 2^h) eq
      dsimp [Piece.stop] at cut internal
      omega
    · obtain ⟨start,stop,cut,_,height⟩ := right q r
      refine ⟨start,stop,lt_of_le_of_ne height (fun eq => ?_)⟩
      have sizes : q.size=p.size := congrArg (fun h : Nat => 2^h) eq
      dsimp [Piece.stop] at stop
      omega
  · intro x hit
    by_cases before : x<k
    · obtain ⟨q,found,inQ⟩ := ls x hit hit.1 before
      exact ⟨q,.inl found,inQ⟩
    · obtain ⟨q,found,inQ⟩ := rs x hit (le_of_not_gt before) hit.2
      exact ⟨q,.inr found,inQ⟩
  · intro a ha b hb;exact (left a ha).2.2.2.1.trans (right b hb).2.2.1

theorem length_sum (a b : Nat) (bounds : a≤b) (pieces : List Piece)
    (within : ∀p∈pieces,a≤p.start ∧ p.stop≤b) (sorted : pieces.Pairwise (fun x y => x.stop≤y.start)) :
    (pieces.map Piece.size).sum+a≤b := by
  induction pieces generalizing a with
  | nil => simpa using bounds
  | cons p rest ih =>
    obtain ⟨lower,upper⟩ := within p List.mem_cons_self
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp sorted
    have work := ih p.stop upper (fun j hj => ⟨sep _ hj,(within _ (List.mem_cons_of_mem _ hj)).2⟩) tail
    simp only [List.map_cons,List.sum_cons]
    dsimp [Piece.stop] at work
    omega

structure Index (n : Nat) where
  regs : State n
  height : Vector Nat n

structure Changes (n : Nat) where
  out : Index n
  touched : Nat

noncomputable def writeAll (pieces : List Piece) (bounded : ∀q∈pieces,q.stop≤n) (index : Index n) : Changes n :=
  match pieces with
  | [] => ⟨index,0⟩
  | p::rest =>
    let cap := bounded p List.mem_cons_self
    let tag := first p cap
    let placed := install p cap index.regs
    let next := writeAll rest (fun q h => bounded q (List.mem_cons_of_mem p h))
      ⟨placed.1,put index.height tag p.height⟩
    ⟨next.out,placed.2+next.touched⟩

theorem writes (pieces : List Piece) (bounded : ∀q∈pieces,q.stop≤n) (index : Index n) :
    (writeAll pieces bounded index).touched=(pieces.map Piece.size).sum := by
  induction pieces generalizing index with
  | nil => rfl
  | cons p rest ih =>
    simp only [writeAll,List.map_cons,List.sum_cons,ih]
    rw [(NativeSplitPaint.installed p ..).1]

theorem exterior (pieces : List Piece) (bounded : ∀q∈pieces,q.stop≤n) (index : Index n) (x : Fin n)
    (outside : ∀p∈pieces,¬p.Has x.val) :
    let out := (writeAll pieces bounded index).out
    out.regs.member.get x=index.regs.member.get x ∧ out.height.get x=index.height.get x ∧
      out.regs.pieceMin.get x=index.regs.pieceMin.get x ∧ out.regs.price=index.regs.price ∧
        out.regs.interval=index.regs.interval ∧ out.regs.intervalMin=index.regs.intervalMin := by
  induction pieces generalizing index with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons p rest ih =>
    let cap := bounded p List.mem_cons_self
    let tag := first p cap
    let placed := install p cap index.regs
    let next : Index n := ⟨placed.1,put index.height tag p.height⟩
    have free := outside p List.mem_cons_self
    have ne : tag≠x := by
      intro eq;apply free
      rw [←eq]
      exact ⟨le_rfl,by change p.start<p.start+2^p.height;exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
    have mid := NativeSplitPaint.installed p cap index.regs
    have later := ih (fun q h => bounded q (List.mem_cons_of_mem _ h)) next (fun q h => outside q (List.mem_cons_of_mem _ h))
    obtain ⟨mem,h,win,price,interval,intervalMin⟩ := later
    refine ⟨mem.trans ?_,h.trans ?_,win.trans ?_,price.trans mid.2.1,interval.trans mid.2.2.1,intervalMin.trans mid.2.2.2.1⟩
    · exact (mid.2.2.2.2.1 x).trans (ite_eq_right free)
    · change (put index.height tag p.height).get x=_;simp [ne]
    · exact mid.2.2.2.2.2.2.2 x (Ne.symm ne)

theorem interior (pieces : List Piece) (bounded : ∀q∈pieces,q.stop≤n) (index : Index n)
    (sorted : pieces.Pairwise (fun x y => x.stop≤y.start)) (p : Piece) (member : p∈pieces)
    (x : Fin n) (hit : p.Has x.val) :
    let out := (writeAll pieces bounded index).out
    let tag := first p (bounded p member)
    out.regs.member.get x=tag ∧ out.height.get tag=p.height ∧
      p.Has (out.regs.pieceMin.get tag).val ∧
      (∀ y : Fin n,p.Has y.val → index.regs.price.get (out.regs.pieceMin.get tag)≤index.regs.price.get y) := by
  induction pieces generalizing index with
  | nil => contradiction
  | cons q rest ih =>
    let cap := bounded q List.mem_cons_self
    let tag := first q cap
    let placed := install q cap index.regs
    let next : Index n := ⟨placed.1,put index.height tag q.height⟩
    have ready := NativeSplitPaint.installed q cap index.regs
    have later := fun p h => bounded p (List.mem_cons_of_mem q h)
    obtain ⟨separate,order⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp member with eq|old
    · subst p
      have unused (i : Fin n) (inside : q.Has i.val) (b) (hb : b∈rest) : ¬b.Has i.val :=
        fun bad => (not_le_of_gt inside.2) ((separate b hb).trans bad.1)
      have tagIn : q.Has tag.val := ⟨le_rfl,by change q.start<q.start+2^q.height;exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩
      have tailX := exterior rest later next x (unused x hit)
      have tailTag := exterior rest later next tag (unused tag tagIn)
      refine ⟨tailX.1.trans ((ready.2.2.2.2.1 x).trans (ite_eq_left hit)),tailTag.2.1.trans ?_,?_,?_⟩
      · change (put index.height tag q.height).get tag=_;simp
      · change q.Has ((writeAll rest later next).out.regs.pieceMin.get tag).val
        rw [tailTag.2.2.1];exact ready.2.2.2.2.2.1
      · intro y inY
        change index.regs.price.get ((writeAll rest later next).out.regs.pieceMin.get tag)≤index.regs.price.get y
        rw [tailTag.2.2.1];exact ready.2.2.2.2.2.2.1 y inY
    · exact ih later next order old

/-- The base cut only rewrites the leaves of the old piece actually split.
On every one, the new height potential decreases strictly. -/
noncomputable def cut (p : Piece) (k : Nat) (internal : p.start<k ∧ k<p.stop) (cap : p.stop≤n) (s : Index n) :=
  writeAll (shards p k) (fun q found => ((divided p k internal).1 q found).2.1.trans cap) s

theorem local_work (p : Piece) (k : Nat) (internal : p.start<k ∧ k<p.stop) (cap : p.stop≤n) (s : Index n) :
    let out := cut p k internal cap s
    out.touched≤p.size ∧
    (∀ x : Fin n,p.Has x.val → out.out.height.get (out.out.regs.member.get x)<p.height) := by
  obtain ⟨small,coverage,order⟩ := divided p k internal
  let bound := fun q found => (small q found).2.1.trans cap
  refine ⟨?_,?_⟩
  · change (writeAll _ _ s).touched≤_
    rw [writes]
    have range := length_sum p.start p.stop (Nat.le_add_right ..) (shards p k)
      (fun q h => ⟨(small q h).1,(small q h).2.1⟩) order
    dsimp [Piece.stop] at range
    omega
  · intro x hit
    obtain ⟨q,found,inside⟩ := coverage _ hit
    obtain ⟨m,h,_,_⟩ := interior (shards p k) bound s order q found x inside
    change (writeAll (shards p k) bound s).out.height.get ((writeAll (shards p k) bound s).out.regs.member.get x)<_
    rw [m,h]
    exact (small q found).2.2

end UndirectedSSSP.NativeSplitCut
