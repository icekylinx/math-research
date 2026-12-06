import NativeSplitLayout

/-! Sum the heights read through the actual two-level handle registers.
Every physical repaint spends one unit of this reserve, independent of
the order of splits or the distribution of minima. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitPotential

open NativeSplitPieces (Piece cover)
open NativeSplitPaint (first)
open NativeSplitCut (Index)
open NativeSplitBase (Tape current top subcap carve split)
open NativeSplitLayout (Segment Full Inside)
open scoped BigOperators
local instance (p : Piece) (x : Nat) : Decidable (p.Has x) := by unfold Piece.Has;infer_instance

def stored (s : Index n) (x : Fin n) := s.height.get (s.regs.member.get x)
def potential (s : Index n) := ∑ x : Fin n, stored s x

private theorem amount (p : Piece) (cap : p.stop≤n) :
    (∑i : Fin n,if p.Has i.val then (1:Nat) else 0)=p.size := by
  let slots := Finset.univ.filter fun x : Fin n => p.Has x.val
  have count : (Finset.univ : Finset (Fin p.size)).card=slots.card := by
    let place (i : Fin p.size) : Fin n := ⟨p.start+i.val,by have := i.isLt; change p.start+p.size≤n at cap;omega⟩
    apply Finset.card_bij (fun i _ => place i)
    · intro i _
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩
    · intro a _ b _ eq
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq : p.start+a.val=p.start+b.val))
    · intro j m
      have inside := (Finset.mem_filter.mp m).2
      change p.start≤j.val ∧ j.val<p.start+p.size at inside
      let i : Fin p.size := ⟨j.val-p.start,by omega⟩
      exact ⟨i,Finset.mem_univ _,Fin.ext (by change p.start+(j.val-p.start)=j.val;omega)⟩
  rw [Finset.sum_boole]
  simpa [slots] using count.symm

theorem representative (s : Tape h) (valid : Full s) (x : Fin (2^h)) :
    s.cells.regs.member.get (s.cells.regs.member.get x)=s.cells.regs.member.get x := by
  obtain ⟨lo,hi,seg,where_⟩ := valid x
  have lookup := seg.find x where_
  let p := current s x
  have tag := seg.member p lookup.2.1 x lookup.2.2
  rw [tag]
  apply seg.member p lookup.2.1
  exact ⟨le_rfl,by change p.start<p.start+2^p.height;exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩

theorem charged (s : Tape h) (valid : Full s) (i : Fin (2^h)) :
    let p := current s i
    let out := carve p i.val s.cells
    out.repainted+potential out.state≤potential s.cells := by
  let p := current s i
  obtain ⟨lo,hi,seg,inside⟩ := valid i
  have info := seg.find i inside
  have old (x : Fin (2^h)) : s.cells.regs.member.get x=first p (subcap h lo.val hi p info.2.1) ↔ p.Has x.val :=
    NativeSplitLayout.piece_iff valid seg p info.2.1 x
  by_cases active : p.start<i.val ∧ i.val<p.stop ∧ p.stop≤2^h
  · let local_ : p.start<i.val ∧ i.val<p.stop := ⟨active.1,active.2.1⟩
    let u := NativeSplitCut.cut p i.val local_ active.2.2 s.cells
    obtain ⟨cost,height⟩ := NativeSplitCut.local_work p i.val local_ active.2.2 s.cells
    obtain ⟨pieces,_,_⟩ := NativeSplitCut.divided p i.val local_
    have away (x : Fin (2^h)) (miss : ¬p.Has x.val) (q) (found : q∈NativeSplitCut.shards p i.val) : ¬q.Has x.val :=
      fun hit => miss ⟨(pieces q found).1.trans hit.1,hit.2.trans_le (pieces q found).2.1⟩
    have bound := fun q found => (pieces q found).2.1.trans active.2.2
    have spent (x : Fin (2^h)) : (if p.Has x.val then 1 else 0)+stored u.out x≤stored s.cells x := by
      by_cases member : p.Has x.val
      · have oldHeight := seg.height p info.2.1
        have w := height x member
        change stored u.out x<p.height at w
        change (if p.Has x.val then 1 else 0)+stored u.out x≤s.cells.height.get (s.cells.regs.member.get x)
        rw [ite_eq_left member,(old x).mpr member,oldHeight]
        omega
      · have notTag : ¬p.Has (s.cells.regs.member.get x).val := by
          intro hits
          apply member
          apply (old x).mp
          rw [←representative s valid x]
          exact (old _).mpr hits
        have ex := NativeSplitCut.exterior (NativeSplitCut.shards p i.val) bound s.cells x (away x member)
        have tag := NativeSplitCut.exterior (NativeSplitCut.shards p i.val) bound s.cells (s.cells.regs.member.get x)
          (away _ notTag)
        simp only [member,↓reduceIte,zero_add,stored]
        change u.out.height.get (u.out.regs.member.get x)≤_
        rw [show u.out.regs.member.get x=s.cells.regs.member.get x from ex.1]
        exact tag.2.1.le
    have all := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => spent x)
    rw [Finset.sum_add_distrib,amount p active.2.2] at all
    change p.size+potential u.out≤potential s.cells at all
    change (carve p i.val s.cells).repainted+potential (carve p i.val s.cells).state≤_
    simp only [carve,active]
    change u.touched+potential u.out≤potential s.cells
    exact (Nat.add_le_add_right cost _).trans all
  · change (carve p i.val s.cells).repainted+potential (carve p i.val s.cells).state≤_
    simp [carve,active]

/-- Reassigning the two lists of interval winners leaves each leaf's
dyadic potential equal to the result of the sole physical cut. -/
theorem split_paid (s : Tape h) (valid : Full s) (i : Fin (2^h)) :
    let out := split s i
    out.probes+out.repainted+potential out.state.cells≤10+32*h+potential s.cells := by
  have count := (NativeSplitLayout.measured s valid i).1
  have core := charged s valid i
  dsimp only
  suffices spent : (split s i).repainted+potential (split s i).state.cells≤potential s.cells by omega
  simp only [split]
  split
  · let g := s.cells.regs.group i
    let stop := s.ends.get g
    let cut := carve (current s i) i.val s.cells
    let l := cover g.val i.val (top h)
    let r := cover i.val stop (top h)
    let left := NativeSplitIntervals.label cut.state.regs g l.pieces (subcap h g.val i.val)
    let right := NativeSplitIntervals.label left.1 i r.pieces (subcap h i.val stop)
    have lm : left.1.member=cut.state.regs.member := (NativeSplitIntervals.measured ..).2.1
    have rm : right.1.member=left.1.member := (NativeSplitIntervals.measured ..).2.1
    have keep : potential ({cut.state with regs:=right.1} : Index (2^h))=potential cut.state := by
      unfold potential stored;simp only [rm,lm]
    change cut.repainted+potential ({cut.state with regs:=right.1} : Index (2^h))≤_
    rw [keep]
    change cut.repainted+potential cut.state≤_ at core
    exact core
  · simp

theorem start (h : Nat) (v : Vector NativeSplitRegisters.Price (2^h)) :
    potential (NativeSplitBase.initial h v).cells=2^h*h := by
  unfold potential stored
  have eq (x : Fin (2^h)) : (NativeSplitBase.initial h v).cells.height.get
      ((NativeSplitBase.initial h v).cells.regs.member.get x)=h := Vector.getElem_replicate _
  simp [eq]

end UndirectedSSSP.NativeSplitPotential
