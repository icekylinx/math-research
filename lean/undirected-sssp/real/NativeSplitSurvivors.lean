import NativeSplitLayout

/-! The midpoint repaint preserves every unaffected saved minimum. Every
piece in either new interval, including the pieces that straddle neither
endpoint, has a real winning leaf with its current raw price. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitSurvivors

open NativeSplitPieces (Piece cover)
open NativeSplitCut (Index shards writeAll)
open NativeSplitPaint (first)
open NativeSplitBase (Tape current subcap top carve)
open NativeSplitLayout (Segment Inside Full)

structure Named (s : Index n) (p : Piece) (cap : p.stop≤n) : Prop where
  members : ∀x : Fin n,p.Has x.val → s.regs.member.get x=first p cap
  height : s.height.get (first p cap)=p.height
  attained : p.Has (s.regs.pieceMin.get (first p cap)).val
  smallest : ∀x : Fin n,p.Has x.val → s.regs.price.get (s.regs.pieceMin.get (first p cap))≤s.regs.price.get x

private theorem at_zero (p : Piece) (cap : p.stop≤n) : p.Has (first p cap).val :=
  ⟨le_rfl,Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩

theorem existing {s : Tape h} (valid : Full s) (ready : NativeSplitRegisters.Ready s.cells.regs) {lo hi}
    (seg : Segment s lo hi) {p : Piece} (m : p∈(cover lo.val hi (top h)).pieces) :
    Named s.cells p (subcap h lo.val hi p m) := by
  let cap := subcap h lo.val hi p m
  let tag := first p cap
  have own : s.cells.regs.member.get tag=tag := seg.member p m tag (at_zero p cap)
  have property := ready.1 tag
  rw [own] at property
  refine ⟨seg.member p m,seg.height p m,(NativeSplitLayout.piece_iff valid seg p m _).mp property.1,?_⟩
  intro x hit
  have point := (ready.1 x).2
  rw [seg.member p m x hit] at point
  exact point

theorem stable (ps : List Piece) (bound : ∀q∈ps,q.stop≤n) (s : Index n) :
    let out := (writeAll ps bound s).out
    out.regs.price=s.regs.price ∧ out.regs.interval=s.regs.interval ∧ out.regs.intervalMin=s.regs.intervalMin := by
  induction ps generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p rest ih =>
    let cap := bound p List.mem_cons_self
    let placed := NativeSplitPaint.install p cap s.regs
    let next : Index n := ⟨placed.1,NativeSplitRegisters.put s.height (first p cap) p.height⟩
    have physical := NativeSplitPaint.installed p cap s.regs
    obtain ⟨a,b,c⟩ := ih (fun q h => bound q (List.mem_cons_of_mem _ h)) next
    exact ⟨a.trans physical.2.1,b.trans physical.2.2.1,c.trans physical.2.2.2.1⟩

theorem stationary (p : Piece) (k : Nat) (s : Index n) :
    let out := (carve p k s).state
    out.regs.price=s.regs.price ∧ out.regs.interval=s.regs.interval ∧ out.regs.intervalMin=s.regs.intervalMin := by
  simp only [carve];split
  · exact stable ..
  · exact ⟨rfl,rfl,rfl⟩

theorem spared {q p : Piece} (k : Nat) {s : Index n} {cap : q.stop≤n} (cached : Named s q cap)
    (apart : ∀ x,q.Has x → ¬p.Has x) : Named (carve p k s).state q cap := by
  simp only [carve];split
  · rename_i active
    have part := (NativeSplitCut.divided p k ⟨active.1,active.2.1⟩).1
    let bound := fun j hj => (part j hj).2.1.trans active.2.2
    let old := fun (i : Fin n) (hit : q.Has i.val) => NativeSplitCut.exterior (shards p k) bound s i
      (fun j hj yes => apart i.val hit ⟨(part j hj).1.trans yes.1,yes.2.trans_le (part j hj).2.1⟩)
    let out := (writeAll (shards p k) bound s).out
    change Named out q cap
    have owner := old (first q cap) (at_zero q cap)
    have w : out.regs.pieceMin.get (first q cap)=s.regs.pieceMin.get (first q cap) := owner.2.2.1
    have prices : out.regs.price=s.regs.price := owner.2.2.2.1
    exact ⟨fun x yes => (old x yes).1.trans (cached.members x yes),owner.2.1.trans cached.height,
      w ▸ cached.attained,fun x yes => by rw [w,prices];exact cached.smallest x yes⟩
  · exact cached

theorem created {p q : Piece} (k : Nat) (inside : p.start<k ∧ k<p.stop) (cap : p.stop≤n)
    (found : q∈shards p k) (s : Index n) : Named (carve p k s).state q
      (((NativeSplitCut.divided p k inside).1 q found).2.1.trans cap) := by
  have geometry := NativeSplitCut.divided p k inside
  let bound := fun j hj => (geometry.1 j hj).2.1.trans cap
  let tag := first q (bound q found)
  let out := (writeAll (shards p k) bound s).out
  have fixed : (carve p k s).state=out := by simp [carve,inside.1,inside.2,cap];rfl
  rw [fixed]
  have installed := NativeSplitCut.interior (shards p k) bound s geometry.2.2 q found
  obtain ⟨_,level,attained,minimum⟩ := installed tag (at_zero q _)
  have values : out.regs.price=s.regs.price := (stable (shards p k) bound s).1
  refine ⟨fun x hit => (installed x hit).1,level,attained,?_⟩
  intro x hit;rw [values];exact minimum x hit

/-- Piece cache correctness after a cut, proven from its previous tape.
A caller supplies neither its winning leaf nor a certificate of it. -/
theorem recovered {s : Tape h} (valid : Full s) (ready : NativeSplitRegisters.Ready s.cells.regs)
    {lo hi} (seg : Segment s lo hi) (i : Fin (2^h)) (inside : Inside lo.val hi i)
    {q : Piece} (found : q∈(cover lo.val i.val (top h)).pieces ∨ q∈(cover i.val hi (top h)).pieces) :
    Named (carve (current s i) i.val s.cells).state q
      (by rcases found with a|b;exact subcap h _ _ q a;exact subcap h _ _ q b) := by
  let p := current s i
  have locate := seg.find i inside
  have sorted := (NativeSplitPieces.partition lo.val hi (top h)).2.2
  obtain ⟨old,m,what⟩ := NativeSplitRefinement.origin lo.val i.val hi ⟨inside.1,inside.2.le⟩ (top h) q found
  rcases what with eq|⟨a,b,new_⟩
  · subst old
    by_cases same : q=p
    · subst q
      have noCross : ¬(p.start<i.val ∧ i.val<p.stop ∧ p.stop≤2^h) := by
        intro hit
        rcases found with earlier|later
        · have range := ((NativeSplitPieces.partition lo.val i.val (top h)).1 p earlier).2.2.2.1
          omega
        · have range := ((NativeSplitPieces.partition i.val hi (top h)).1 p later).2.2.1
          omega
      change Named (carve p i.val s.cells).state p _
      rw [carve, dite_eq_right noCross]
      exact existing valid ready seg m
    · exact spared i.val (existing valid ready seg m) (fun _ qHit => NativeSplitLayout.disjoint sorted m locate.2.1 same qHit)
  · have here : old.Has i.val := ⟨a.le,b⟩
    have same : old=p := by
      by_contra diff
      exact NativeSplitLayout.disjoint sorted m locate.2.1 diff here locate.2.2
    subst old
    exact created i.val ⟨a,b⟩ (subcap h _ _ p m) new_ s.cells

end UndirectedSSSP.NativeSplitSurvivors
