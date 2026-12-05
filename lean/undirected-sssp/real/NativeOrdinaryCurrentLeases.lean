import NativeOrdinaryForeignLeases

/-! Cold ranges in every packet's saved cache are genuine current
components of the shared physical split bank after any ticket prefix. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCurrentLeases
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered plans offsets Runtime)
open NativeOrdinaryPhysicalLeases (Leases)
open NativeOrdinaryDistributedSweep (Shared)
open NativeCappedFenceSweep (Bank Good)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h)
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "plan" => fun (i : I) => NativeBranchPieceScan.compile P (entry P i) (registered P i)
local notation "L" => fun (i : I) => Leases P (entry P i) (registered P i)

theorem other (i k : I) (different : k≠i) (j : Nat) (s : Runtime P)
    (old : L i (s.caches.read i) s.shared) :
    L i (s.caches.read i)
      ((NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k)).tick j (s.caches.read k) s.shared).2 := by
  have apart (piece : (entry P k).1=(entry P i).1) :
      (plan i).range.last.val+1≤(plan k).range.first.val ∨ (plan k).range.last.val<(plan i).range.first.val := by
    have sep := NativeOrdinaryPacketSeparation.apart P i k piece.symm (Ne.symm different)
    rw [NativeOrdinarySlotOwners.span P i,NativeOrdinarySlotOwners.span P k] at sep
    exact sep
  obtain ⟨mask,formed,sorted,bounded,live⟩ := old
  have protected_ := NativeOrdinaryForeignLeases.tick P (entry P k) (registered P k) (entry P i).1
    (plan i).range.first.val ((plan i).range.last.val+1) apart j (s.caches.read k) s.shared
  have tape := NativeOrdinaryFinalProbe.tape P i
  rw [tape] at formed
  obtain ⟨next,ready,keep⟩ := protected_ mask formed
  refine ⟨next,?_,sorted,bounded,?_⟩
  · rw [tape];exact ready
  · intro item mem
    cases item with
    | cold range =>
      apply (NativeCappedFenceSweep.cold ..).mpr
      exact keep range (bounded _ mem) ((NativeCappedFenceSweep.cold ..).mp (live _ mem))
    | hot index memo => exact ⟨trivial,fun _ h => (List.not_mem_nil h).elim⟩

def Valid (s : Runtime P) := ∀i : I,L i (s.caches.read i) s.shared

theorem history (past : List (A×Nat)) : Valid P (st past) := by
  induction past using List.reverseRecOn with
  | nil =>
    intro i
    change L i ((NativeOrdinaryDistributedAgenda.initial P (plans P)).caches.read i) _
    rw [show ((NativeOrdinaryDistributedAgenda.initial P (plans P)).caches.read i)=((plans P).read i).fresh
      from NativeOrdinaryWorldBanks.prepared _ i,
      show (plans P).read i=NativeOrdinaryDistributedSweep.compile P (entry P i) (registered P i)
      from NativeOrdinaryWorldBanks.prepared _ i]
    exact NativeOrdinaryPhysicalLeases.initial P i
  | append_singleton past q ih =>
    obtain ⟨a,j⟩ := q
    have eq : st (past++[(a,j)])=visit_ a j (st past) := by
      simp [NativeOrdinaryDistributedHistory.execute,List.foldl_append]
    intro i
    rw [eq]
    unfold NativeOrdinaryDistributedAgenda.visit
    split
    · rename_i valid
      let k : I := ⟨j,valid⟩
      have code : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) :=
        NativeOrdinaryWorldBanks.prepared _ k
      by_cases selected : k=i
      · obtain rfl := selected
        dsimp only
        rw [NativeOrdinaryWorldBanks.written,code]
        exact NativeOrdinaryPhysicalLeases.tick P (entry P k) (registered P k) _ _ _
          (NativeOrdinaryDistributedCallBounds.once P past a k) (ih k)
      · dsimp only
        rw [NativeOrdinaryWorldBanks.other _ k i _ selected,code]
        exact other P i k selected _ (st past) (ih i)
    · exact ih i

theorem cold (past : List (A×Nat)) (i : I) (r : NativeColdIntervals.Range (NativeBranchPieceAccess.height P (entry P i).1))
    (mem : NativeColdOrder.Item.cold r∈((st past).caches.read i).items) : ∃mask,
    Bank (plan i).slots (NativeOrdinaryWorldReplay.view P (entry P i) (st past).shared) mask ∧
    NativeSplitScopes.Span mask r.first r.last := by
  obtain ⟨mask,bank,_,_,good⟩ := history P past i
  exact ⟨mask,bank,(NativeCappedFenceSweep.cold ..).mp (good _ mem)⟩

end UndirectedSSSP.NativeOrdinaryCurrentLeases
