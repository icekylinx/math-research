import NativeOrdinaryRepresentedBanks
import NativeOrdinaryPacketFences

/-! Each installed packet boundary survives the full initial fold of physical piece splits. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryFenceInitialization
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared Cache Memo)
open NativeOrdinaryWorldBanks (Banks Physical)
open NativeOrdinaryWorldSweep (Driver Acc sweep)
open NativeOrdinaryDistributedAgenda (Runtime entry registered plans offsets)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 550000
variable {n m h : Nat} (P : Input n m h)



open NativeOrdinaryPacketFences (Sealed)
local notation "extents" => NativeBranchPieceAccess.region P
local notation "split_" => NativeOrdinaryWorldBanks.divide P extents
local notation "area" => NativeOrdinaryWorldBanks.scope P extents
variable (target : Packet P)

def Boundary (a : NativeBranchPieces.Piece P) (mask : NativeSplitBlocks.Index (NativeBranchPieceAccess.height P a)→Prop) :=
  ∀same : target.1=a,Sealed (same ▸ area target) mask

def Tracked (bins : Banks P) := ∀a,∃mask,
  NativeCappedFenceSweep.Bank (NativeBranchPieceAccess.handles P a) (bins.read a) mask ∧ Boundary P target a mask

theorem write (bins : Banks P) (a : NativeBranchPieces.Piece P) (s : Physical P a)
    (formed : ∃mask,NativeCappedFenceSweep.Bank (NativeBranchPieceAccess.handles P a) s mask ∧ Boundary P target a mask)
    (old : Tracked P target bins) : Tracked P target (bins.write a s) := by
  intro b
  by_cases same : a=b
  · subst b
    rwa [NativeOrdinaryWorldBanks.written]
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ same]
    exact old b

theorem separated (r : Packet P) (bins : Banks P) (old : Tracked P target bins) :
    Tracked P target (split_ bins r) := by
  obtain ⟨mask,formed,protected_⟩ := old r.1
  apply write P target bins r.1 _ _ old
  refine ⟨NativeColdIntervals.after mask (area r),NativeColdIntervals.actual formed.1 formed.2 _,?_⟩
  intro same
  exact NativeOrdinaryPacketFences.preserved (protected_ same) _

theorem installed (bins : Banks P) (old : NativeOrdinaryRepresentedBanks.Formed P bins) :
    Tracked P target (split_ bins target) := by
  intro a
  by_cases same : target.1=a
  · subst a
    unfold NativeOrdinaryWorldBanks.divide
    rw [NativeOrdinaryWorldBanks.written]
    obtain ⟨mask,formed⟩ := old target.1
    refine ⟨NativeColdIntervals.after mask (area target),NativeColdIntervals.actual formed.1 formed.2 _,?_⟩
    intro eq
    exact NativeOrdinaryPacketFences.cut _ _
  · unfold NativeOrdinaryWorldBanks.divide
    rw [NativeOrdinaryWorldBanks.other _ _ _ _ same]
    obtain ⟨mask,formed⟩ := old a
    exact ⟨mask,formed,fun eq => (same eq).elim⟩

theorem initial (saved : target∈rows P) : Tracked P target (NativeOrdinaryWorldBanks.initial P) := by
  obtain ⟨before,after_,eq⟩ := List.append_of_mem saved
  let init := NativeOrdinaryWorldBanks.mounted P
  have formed : NativeOrdinaryRepresentedBanks.Formed P init := by
    intro a
    rw [show init=NativeOrdinaryWorldBanks.mounted P from rfl,NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared]
    exact ⟨fun _ => False,(NativeColdPhysical.first _ _).2⟩
  have prepare (ls : List (Packet P)) (bins : Banks P) (good : NativeOrdinaryRepresentedBanks.Formed P bins) :
      NativeOrdinaryRepresentedBanks.Formed P (ls.foldl split_ bins) := by
    induction ls generalizing bins with
    | nil => exact good
    | cons r rs ih => exact ih _ (NativeOrdinaryRepresentedBanks.divided P r bins good)
  have finish (ls : List (Packet P)) (bins : Banks P) (good : Tracked P target bins) :
      Tracked P target (ls.foldl split_ bins) := by
    induction ls generalizing bins with
    | nil => exact good
    | cons r rs ih => exact ih _ (separated P target r bins good)
  change Tracked P target ((rows P).foldl split_ init)
  rw [eq,List.foldl_append,List.foldl_cons]
  exact finish _ _ (installed P target _ (prepare before init formed))

end UndirectedSSSP.NativeOrdinaryFenceInitialization
