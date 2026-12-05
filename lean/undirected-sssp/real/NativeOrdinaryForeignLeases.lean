import NativeOrdinaryPhysicalLeases

/-! A packet shares its bank with every other packet in the same piece.
A foreign visit protects every current interval inside the waiting packet,
while still applying all of its actual exterior offers to that bank. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryForeignLeases
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchPieces (Piece)
open NativeOrdinaryWorldBanks (Physical Banks)
open NativeOrdinaryDistributedSweep (Cache Memo Shared)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeColdIntervals (Range Within)
open NativeCappedFenceSweep (Bank Inside)
open NativeCappedPartitionStep (Idle)
open NativeOrdinaryWorldSweep (Acc sweep)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1100000
variable {n m h : Nat} (P : Input n m h)

def Protects (a : Piece P) (lo hi : Nat) (b c : Banks P) := ∀mask,
  Bank (NativeBranchPieceAccess.handles P a) (b.read a) mask →
  ∃next,Bank (NativeBranchPieceAccess.handles P a) (c.read a) next ∧
    ∀q,Inside lo hi q→Idle mask q→Idle next q

theorem refl (a : Piece P) (lo hi : Nat) (b : Banks P) : Protects P a lo hi b b :=
  fun mask bank => ⟨mask,bank,fun _ _ ok => ok⟩

theorem trans {a : Piece P} {lo hi : Nat} {b c e : Banks P} (first : Protects P a lo hi b c)
    (last : Protects P a lo hi c e) : Protects P a lo hi b e := by
  intro mask bank
  obtain ⟨mid,formed,one⟩ := first mask bank
  obtain ⟨next,ready,two⟩ := last mid formed
  exact ⟨next,ready,fun q inside ok => two q inside (one q inside ok)⟩

theorem mail (a : Piece P) (lo hi : Nat) (ds : List (NativeOrdinaryMailbox.Deposit P)) (b : Banks P) :
    Protects P a lo hi b (ds.foldl (fun bins z => NativeOrdinaryWorldBanks.offer P z bins) b) :=
  fun mask ready => ⟨mask,NativeOrdinaryPhysicalLeases.mail P ds b a mask ready,fun _ _ ok => ok⟩

variable (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "f" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "k" => r.2.tail.length
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved

theorem child (i : Fin (k+1)) : Within (plan).range ((plan).child.bounds.get i) := by
  let b := NativeOrdinaryPieceGeometry.bands P r saved
  have bounded := (NativeCappedBands.members b 0 (Fin.last k) i (Nat.zero_le _)).mpr
    ⟨Nat.zero_le _,Nat.lt_succ_iff.mp i.isLt⟩
  rw [NativeCappedBands.full b] at bounded
  rw [NativeOrdinaryPieceGeometry.indexed P r saved i]
  exact bounded

theorem probe (a : Piece P) (lo hi : Nat)
    (separated : r.1=a → hi≤(plan).range.first.val ∨ (plan).range.last.val<lo)
    (j : Nat) (range : Range H) (opened : Vector Bool (k+1)) (w : Shared P) :
    Protects P a lo hi w.banks ((d j).probe range opened w).1.banks := by
  intro mask bank
  let step := NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (f j) range opened (w.banks.read r.1)
  change ∃next,Bank _ ((w.banks.write r.1 step.physical).read a) next ∧ _
  by_cases eq : r.1=a
  · subst a
    rw [NativeOrdinaryWorldBanks.written]
    have tape : (plan).slots=NativeBranchPieceAccess.handles P r.1 := NativeOrdinaryWorldBanks.prepared _ _
    rw [←tape] at bank ⊢
    have ready := NativeCappedPartitionStep.formed (plan).slots #[] (plan).gaps (plan).child (f j) range opened
      (w.banks.read r.1) bank.1 bank.2
    refine ⟨NativeColdPivot.mask mask (plan).child step.pivot,ready,?_⟩
    intro q inside idle
    cases answer : step.pivot with
    | none => exact idle
    | some p =>
      have within_ := child P r saved p.index
      apply NativeColdIntervals.outside q _ idle
      rcases separated rfl with below|above
      · exact .inl (inside.2.trans_le (below.trans within_.1))
      · exact .inr (within_.2.trans_lt (above.trans_le inside.1))
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ eq]
    exact ⟨mask,bank,fun _ _ ok => ok⟩

theorem tick (a : Piece P) (lo hi : Nat)
    (separated : r.1=a → hi≤(plan).range.first.val ∨ (plan).range.last.val<lo)
    (j : Nat) (cache : Cache P r saved) (w : Shared P) :
    Protects P a lo hi w.banks (((op).tick j cache w).2.banks) := by
  let R := fun (u v : Shared P) => Protects P a lo hi u.banks v.banks
  let acc : Acc (Shared P) (Memo P r saved) H k := ⟨w,cache.opened,[],0,0,0,0⟩
  let done_ := sweep (d j) cache.items acc
  have across : R w done_.state := NativeOrdinaryWorldEffects.swept (d j) R
    (fun _ => refl P a lo hi _) (trans P) (probe P r saved a lo hi separated j)
    (fun _ _ _ => mail P a lo hi _ _) cache.items acc
  intro mask formed
  obtain ⟨next,ready,unchanged⟩ := across mask formed
  let bank := done_.state.banks
  let paid := NativeColdProgram.fee (bank.read r.1) (1+cache.items.length+done_.served+done_.reverse.reverse.length)
  change ∃later,Bank _ ((bank.write r.1 paid).read a) later ∧ _
  refine ⟨next,?_,unchanged⟩
  by_cases eq : r.1=a
  · subst a;rw [NativeOrdinaryWorldBanks.written];exact ready
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ eq];exact ready

end UndirectedSSSP.NativeOrdinaryForeignLeases
