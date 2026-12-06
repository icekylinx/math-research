import NativeSplitBase

/-! Invariants of the base tape are stated on the real index registers.
The dense handle lookup identifies exactly one current interval and one
maximal dyadic piece, including the physical endpoints of padded leaves. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitLayout

open NativeSplitPieces (Piece cover)
open NativeSplitBase (Tape top current subcap)
open NativeSplitPaint (first)

def Inside (lo hi : Nat) (i : Fin n) := lo≤i.val ∧ i.val<hi

structure Segment (s : Tape h) (lo : Fin (2^h)) (hi : Nat) : Prop where
  nonempty : lo.val<hi
  stop : hi≤2^h
  limit : s.ends.get lo=hi
  member : ∀p,∀m : p∈(cover lo.val hi (top h)).pieces,∀x : Fin (2^h),p.Has x.val →
    s.cells.regs.member.get x=first p (subcap h lo.val hi p m)
  height : ∀p,∀m : p∈(cover lo.val hi (top h)).pieces,s.cells.height.get (first p (subcap h lo.val hi p m))=p.height
  owner : ∀p,∀m : p∈(cover lo.val hi (top h)).pieces,s.cells.regs.interval.get (first p (subcap h lo.val hi p m))=lo

def Full (s : Tape h) := ∀x : Fin (2^h), ∃lo hi,Segment s lo hi ∧ Inside lo.val hi x

private theorem distinct (ps : List Piece) (sort : ps.Pairwise (fun a b => a.stop≤b.start)) (p q : Piece)
    (pm : p∈ps) (qm : q∈ps) : p=q ∨ p.stop≤q.start ∨ q.stop≤p.start := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨edge,rest⟩ := List.pairwise_cons.mp sort
    rcases List.mem_cons.mp pm with rfl|lp <;> rcases List.mem_cons.mp qm with rfl|rp
    · exact .inl rfl
    · exact .inr (.inl (edge _ rp))
    · exact .inr (.inr (edge _ lp))
    · exact ih rest lp rp

theorem disjoint {ps : List Piece} (sorted : ps.Pairwise (fun a b => a.stop≤b.start)) {p q : Piece}
    (pm : p∈ps) (qm : q∈ps) (neq : p≠q) {x : Nat} (hit : p.Has x) : ¬q.Has x := by
  intro other
  rcases distinct ps sorted p q pm qm with eq|before|after
  · exact neq eq
  · exact (not_le_of_gt hit.2) (before.trans other.1)
  · exact (not_le_of_gt other.2) (after.trans hit.1)

theorem Segment.find {s : Tape h} {lo hi} (seg : Segment s lo hi) (x : Fin (2^h)) (inside : Inside lo.val hi x) :
    s.cells.regs.group x=lo ∧ current s x∈(cover lo.val hi (top h)).pieces ∧ (current s x).Has x.val := by
  obtain ⟨p,m,hp⟩ := (NativeSplitPieces.partition lo.val hi (top h)).2.1 x.val (NativeSplitBase.complete _ x) inside.1 inside.2
  have found := seg.member p m x hp
  have root : s.cells.regs.group x=lo := by rw [NativeSplitRegisters.State.group,found];exact seg.owner p m
  have exactP : current s x=p := by
    rw [current,found,seg.height p m]
    rfl
  exact ⟨root,exactP ▸ m,exactP ▸ hp⟩

theorem group_iff {s : Tape h} (full : Full s) {lo hi} (seg : Segment s lo hi) (x : Fin (2^h)) :
    s.cells.regs.group x=lo ↔ Inside lo.val hi x := by
  refine ⟨?_,fun hit => (seg.find x hit).1⟩
  intro group
  obtain ⟨g,k,other,where_⟩ := full x
  obtain rfl : g=lo := (other.find x where_).1.symm.trans group
  have ends : k=hi := other.limit.symm.trans seg.limit
  exact ends ▸ where_

theorem piece_iff {s : Tape h} (full : Full s) {lo hi} (seg : Segment s lo hi) (p : Piece)
    (m : p∈(cover lo.val hi (top h)).pieces) (x : Fin (2^h)) :
    s.cells.regs.member.get x=first p (subcap h lo.val hi p m) ↔ p.Has x.val := by
  refine ⟨?_,fun hit => seg.member p m x hit⟩
  intro tag
  have sameG : s.cells.regs.group x=lo := by rw [NativeSplitRegisters.State.group,tag];exact seg.owner p m
  have info := seg.find x ((group_iff full seg x).mp sameG)
  have pc : current s x=p := by rw [current,tag,seg.height p m];rfl
  exact pc ▸ info.2.2

theorem bounded {s : Tape h} (full : Full s) (x : Fin (2^h)) : (current s x).height≤h := by
  obtain ⟨lo,hi,seg,where_⟩ := full x
  exact ((NativeSplitPieces.partition lo.val hi (top h)).1 _ (seg.find x where_).2.1).2.2.2.2

theorem initial (h : Nat) (prices : Vector NativeSplitRegisters.Price (2^h)) :
    Full (NativeSplitBase.initial h prices) := by
  let s := NativeSplitBase.initial h prices
  let lo := NativeSplitBase.origin h
  have pieces : (cover lo.val (2^h) (top h)).pieces=[top h] := by
    change (NativeSplitPieces.scan 0 (2^h) 0 h ⟨[],0⟩).pieces=[top h]
    rw [NativeSplitPieces.scan.eq_def]
    simp [top]
  let cap : (top h).stop≤2^h := by simp [top,Piece.stop,Piece.size]
  have placed := NativeSplitPaint.installed (top h) cap (NativeSplitBase.blank h prices)
  have all (x : Fin (2^h)) : s.cells.regs.member.get x=lo :=
    (placed.2.2.2.2.1 x).trans (ite_eq_left (NativeSplitBase.complete h x))
  have seg : Segment s lo (2^h) := by
    refine ⟨(NativeSplitBase.origin h).isLt,le_rfl,Vector.getElem_replicate lo.isLt,?_,?_,?_⟩
    · intro p m x _
      obtain rfl := List.mem_singleton.mp (pieces ▸ m)
      exact all x
    · intro p m
      obtain rfl := List.mem_singleton.mp (pieces ▸ m)
      exact Vector.getElem_replicate (first (top h) cap).isLt
    · intro p m
      obtain rfl := List.mem_singleton.mp (pieces ▸ m)
      exact Vector.getElem_replicate (first (top h) cap).isLt
  exact fun x => ⟨lo,2^h,seg,Nat.zero_le _,x.isLt⟩

/-- Split costs have their physical height bound on every valid tape. -/
theorem measured (s : Tape h) (full : Full s) (i : Fin (2^h)) :
    (NativeSplitBase.split s i).probes≤10+32*h ∧ (NativeSplitBase.split s i).repainted≤(current s i).size :=
  NativeSplitBase.split_work s i (bounded full i)

end UndirectedSSSP.NativeSplitLayout
