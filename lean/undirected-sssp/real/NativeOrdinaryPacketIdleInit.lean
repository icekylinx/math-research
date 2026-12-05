import NativeOrdinaryPacketSeparation
import NativeOrdinaryFenceInitialization

/-! The actual initial split bank has exactly one component on each packet,
including packets preceded and followed by other cuts in the same piece. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryPacketIdleInit
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryWorldBanks (Banks)
open NativeColdIntervals (Range Includes)
open NativeSplitBlocks (Index)
open NativeSplitScopes (Same Span)
open NativeOrdinaryPacketFences (Sealed)
set_option quotPrecheck false
set_option maxHeartbeats 900000

def Flat (r : Range h) (mask : Index h→Prop) := ∀x y,Includes r x→Includes r y→Same mask x y

private theorem preserved (r s : Range h) (mask : Index h→Prop) (flat : Flat r mask)
    (apart : r=s ∨ r.last.val<s.first.val ∨ s.last.val<r.first.val) :
    Flat r (NativeColdIntervals.after mask s) := by
  intro x y ix iy
  apply (NativeColdIntervals.relation s x y).mpr
  refine ⟨flat x y ix iy,?_⟩
  obtain ⟨lx,hx⟩ := ix
  obtain ⟨ly,hy⟩ := iy
  rcases apart with eq|lt|gt
  · subst s;omega
  · have := s.ordered;omega
  · have := s.ordered;omega

variable {n m h : Nat} (P : Input n m h)
local notation "extent" => NativeOrdinaryWorldBanks.scope P (NativeBranchPieceAccess.region P)
local notation "divide" => NativeOrdinaryWorldBanks.divide P (NativeBranchPieceAccess.region P)

private def Seen (u : Packet P) (passed : Prop) (b : Banks P) := ∃mask,
  NativeCappedFenceSweep.Bank (NativeBranchPieceAccess.handles P u.1) (b.read u.1) mask ∧
  Flat (extent u) mask ∧ (passed→Sealed (extent u) mask)

private theorem step (u v : Packet P) (saved : u∈rows P) (mem : v∈rows P)
    (passed : Prop) (b : Banks P) (old : Seen P u passed b) :
    Seen P u (passed ∨ v=u) (divide b v) := by
  obtain ⟨mask,bank,flat,prior⟩ := old
  rcases u with ⟨a,p⟩
  rcases v with ⟨c,q⟩
  by_cases eq : c=a
  · subst c
    let u : Packet P := (a,p)
    let v : Packet P := (a,q)
    have separation := NativeOrdinaryPacketSeparation.ranges P u v saved mem rfl
    have split : extent u=extent v ∨ (extent u).last.val<(extent v).first.val ∨
        (extent v).last.val<(extent u).first.val := by
      rcases separation with same|rest
      · have parts := (Prod.mk.inj (show (a,p)=(a,q) from same)).2
        subst q;exact .inl rfl
      · exact .inr rest
    unfold Seen NativeOrdinaryWorldBanks.divide
    rw [NativeOrdinaryWorldBanks.written]
    refine ⟨NativeColdIntervals.after mask (extent v),NativeColdIntervals.actual bank.1 bank.2 _,
      preserved _ _ _ flat split,?_⟩
    rintro (yes|same)
    · exact NativeOrdinaryPacketFences.preserved (prior yes) _
    · have parts := (Prod.mk.inj same).2
      subst q
      exact NativeOrdinaryPacketFences.cut _ _
  · unfold Seen NativeOrdinaryWorldBanks.divide
    rw [NativeOrdinaryWorldBanks.other _ _ _ _ eq]
    refine ⟨mask,bank,flat,?_⟩
    rintro (yes|same)
    · exact prior yes
    · exact (eq (congrArg Prod.fst same)).elim

theorem initial (u : Packet P) (saved : u∈rows P) : ∃mask,
    NativeCappedFenceSweep.Bank (NativeBranchPieceAccess.handles P u.1)
      ((NativeOrdinaryWorldBanks.initial P).read u.1) mask ∧ Span mask (extent u).first (extent u).last := by
  let b := NativeOrdinaryWorldBanks.mounted P
  have start : Seen P u False b := by
    unfold Seen
    rw [show b=NativeOrdinaryWorldBanks.mounted P from rfl,NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared]
    exact ⟨fun _ => False,(NativeColdPhysical.first _ _).2,fun _ _ _ _ _ bad => False.elim bad,False.elim⟩
  have all (ls : List (Packet P)) (inside : ∀v∈ls,v∈rows P) (passed : Prop) (bank : Banks P)
      (ok : Seen P u passed bank) : Seen P u (passed ∨ u∈ls) (ls.foldl divide bank) := by
    induction ls generalizing passed bank with
    | nil =>
      obtain ⟨mask,ready,flat,prior⟩ := ok
      exact ⟨mask,ready,flat,fun yes => prior (by simpa using yes)⟩
    | cons v vs ih =>
      have head := step P u v saved (inside v List.mem_cons_self) passed bank ok
      obtain ⟨mask,ready,flat,prior⟩ := ih (fun x hx => inside x (List.mem_cons_of_mem v hx)) _ _ head
      refine ⟨mask,ready,flat,fun covered => prior ?_⟩
      rcases covered with old|mem
      · exact .inl (.inl old)
      · rcases List.mem_cons.mp mem with eq|rest
        · exact .inl (.inr eq.symm)
        · exact .inr rest
  obtain ⟨mask,ready,flat,boundary⟩ := all (rows P) (fun _ hx => hx) False b start
  refine ⟨mask,ready,?_⟩
  intro x
  have first : Includes (extent u) (extent u).first := ⟨le_rfl,(extent u).ordered⟩
  exact ⟨boundary (.inr saved) _ x first,fun mem => flat _ x first mem⟩

end UndirectedSSSP.NativeOrdinaryPacketIdleInit
