import NativeSplitIntervals
import NativeSplitRefinement

/-! The base handled split--findmin tape. A cut reads its current piece
and interval in constant time, physically divides only the crossing piece,
and rebuilds the two interval minima from their registered dyadic winners.
The counters separate logarithmic pointer work from leaf reassignment. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitBase

open NativeSplitPieces (Piece cover)
open NativeSplitPaint (first)
open NativeSplitRegisters (Price State put)
open NativeSplitCut (Index)

def top (h : Nat) : Piece := ⟨0,h⟩
def origin (h : Nat) : Fin (2^h) := ⟨0,Nat.two_pow_pos _⟩

theorem complete (h : Nat) (x : Fin (2^h)) : (top h).Has x.val := ⟨Nat.zero_le _,by simp [top,Piece.stop,Piece.size]⟩

structure Tape (h : Nat) where
  cells : Index (2^h)
  ends : Vector Nat (2^h)

def blank (h : Nat) (value : Vector Price (2^h)) : State (2^h) :=
  let empty := Vector.replicate (2^h) (origin h)
  ⟨value,empty,empty,empty,empty⟩

def initial (h : Nat) (value : Vector Price (2^h)) : Tape h :=
  let reg := (NativeSplitPaint.install (top h) (by simp [top,Piece.stop,Piece.size]) (blank h value)).1
  ⟨⟨{reg with intervalMin:=reg.pieceMin},Vector.replicate (2^h) h⟩,Vector.replicate (2^h) (2^h)⟩

theorem initial_ready (h : Nat) (value : Vector Price (2^h)) : NativeSplitRegisters.Ready (initial h value).cells.regs := by
  let cap : (top h).stop≤2^h := by simp [top,Piece.stop,Piece.size]
  let reg := (NativeSplitPaint.install (top h) cap (blank h value)).1
  let s := (initial h value).cells.regs
  have placed := NativeSplitPaint.installed (top h) cap (blank h value)
  have all (x : Fin (2^h)) : s.member.get x=first (top h) cap := (placed.2.2.2.2.1 x).trans (ite_eq_left (complete h x))
  have groups (x : Fin (2^h)) : s.group x=first (top h) cap :=
    Vector.getElem_replicate (s.member.get x).isLt
  have prices : s.price=value := placed.2.1
  have smallest (x : Fin (2^h)) : s.price.get (reg.pieceMin.get (first (top h) cap))≤s.price.get x := by
    rw [prices];exact placed.2.2.2.2.2.2.1 x (complete h x)
  constructor
  · intro x
    change s.member.get (reg.pieceMin.get (s.member.get x))=s.member.get x ∧ _
    rw [all x]
    exact ⟨all _,smallest x⟩
  · intro x
    change s.group (reg.pieceMin.get (s.group x))=s.group x ∧ _
    rw [groups x]
    exact ⟨groups _,smallest x⟩

structure Output (X : Type*) where
  state : X
  probes : Nat
  repainted : Nat

def carve (p : Piece) (k : Nat) (s : Index n) : Output (Index n) :=
  if active : p.start<k ∧ k<p.stop ∧ p.stop≤n then
    let l := cover p.start k p
    let r := cover k p.stop p
    let c := NativeSplitCut.writeAll (l.pieces++r.pieces)
      (fun q m => ((NativeSplitCut.divided p k ⟨active.1,active.2.1⟩).1 q m).2.1.trans active.2.2) s
    ⟨c.out,1+l.probes+r.probes+l.pieces.length+r.pieces.length,c.touched⟩
  else ⟨s,1,0⟩

theorem carved (p : Piece) (k : Nat) (s : Index n) :
    let result := carve p k s
    result.probes≤5+16*p.height ∧ result.repainted≤p.size ∧
      (p.start<k ∧ k<p.stop ∧ p.stop≤n → ∀ i : Fin n,p.Has i.val →
        result.state.height.get (result.state.regs.member.get i)<p.height) := by
  simp only [carve]
  split
  · rename_i h
    have a := NativeSplitPieces.logarithmic p.start k p
    have b := NativeSplitPieces.logarithmic k p.stop p
    have c := (NativeSplitPieces.probes p.start k p).2
    have d := (NativeSplitPieces.probes k p.stop p).2
    have paid := NativeSplitCut.local_work p k ⟨h.1,h.2.1⟩ h.2.2 s
    exact ⟨by dsimp only;omega,paid.1,fun _ => paid.2⟩
  · exact ⟨by dsimp only;omega,by simp,fun bad => (by contradiction : False).elim⟩

def current (s : Tape h) (i : Fin (2^h)) : Piece :=
  let tag := s.cells.regs.member.get i
  ⟨tag.val,s.cells.height.get tag⟩

theorem subcap (h lo hi : Nat) (p : Piece) (m : p∈(cover lo hi (top h)).pieces) : p.stop≤2^h :=
  by simpa [top,Piece.stop,Piece.size] using ((NativeSplitPieces.partition lo hi (top h)).1 p m).2.1

def split (s : Tape h) (i : Fin (2^h)) : Output (Tape h) :=
  let g := s.cells.regs.group i
  let stop := s.ends.get g
  if g.val<i.val ∧ i.val<stop then
    let divided := carve (current s i) i.val s.cells
    let l := cover g.val i.val (top h)
    let r := cover i.val stop (top h)
    let first := NativeSplitIntervals.label divided.state.regs g l.pieces (subcap h g.val i.val)
    let next := NativeSplitIntervals.label first.1 i r.pieces (subcap h i.val stop)
    let endTable := put (put s.ends g i.val) i stop
    ⟨⟨{divided.state with regs:=next.1},endTable⟩,
      1+divided.probes+l.probes+r.probes+first.2+next.2,divided.repainted⟩
  else ⟨s,1,0⟩

/-- No hidden interval-length scan occurs in the base data structure.
All work outside the single physically divided old piece is logarithmic. -/
theorem split_work (s : Tape h) (i : Fin (2^h)) (depth : (current s i).height≤h) :
    let out := split s i
    out.probes≤10+32*h ∧ out.repainted≤(current s i).size := by
  simp only [split];split
  · let g := s.cells.regs.group i
    let stop := s.ends.get g
    let cut := carve (current s i) i.val s.cells
    let l := cover g.val i.val (top h)
    let r := cover i.val stop (top h)
    let forward := NativeSplitIntervals.label cut.state.regs g l.pieces (subcap h g.val i.val)
    let next := NativeSplitIntervals.label forward.1 i r.pieces (subcap h i.val stop)
    have a := NativeSplitPieces.logarithmic g.val i.val (top h)
    have b := NativeSplitPieces.logarithmic i.val stop (top h)
    have c := (NativeSplitPieces.probes g.val i.val (top h)).2
    have d := (NativeSplitPieces.probes i.val stop (top h)).2
    have le : forward.2=l.pieces.length := (NativeSplitIntervals.measured ..).1
    have re : next.2=r.pieces.length := (NativeSplitIntervals.measured ..).1
    have cc := carved (current s i) i.val s.cells
    change cut.probes≤5+16*(current s i).height ∧ cut.repainted≤_ ∧ _ at cc
    change 1+cut.probes+l.probes+r.probes+forward.2+next.2≤10+32*h ∧ cut.repainted≤_
    change l.probes≤1+4*h at a
    change r.probes≤1+4*h at b
    change l.pieces.length≤l.probes at c
    change r.pieces.length≤r.probes at d
    exact ⟨by omega,cc.2.1⟩
  · exact ⟨by dsimp only;omega,by simp⟩

def decrease (s : Tape h) (i : Fin (2^h)) (z : ℝ) : Tape h :=
  {s with cells:={s.cells with regs:=NativeSplitRegisters.decrease s.cells.regs i z}}

def lookup (s : Tape h) (i : Fin (2^h)) := NativeSplitRegisters.lookup s.cells.regs i

end UndirectedSSSP.NativeSplitBase
