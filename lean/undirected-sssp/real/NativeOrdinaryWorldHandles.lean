import NativeOrdinaryOuterPrices

/-! Lower bounds on all physical banks survive the actual original-graph mailbox and each exterior probe. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWorldHandles
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryWorldBanks (Banks Physical)
open NativeOrdinaryDistributedSweep (Shared Memo)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeOrdinaryFenceInitialization (Tracked)
open NativeOrdinaryHandlePivot (Lower)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable {n m h : Nat} (P : Input n m h)
private abbrev cost (x : Fin n) : ℝ := (NativeBranchDispatch.distance P x:ℝ)
def Safe (s : Banks P) := ∀a,Lower (cost P) (s.read a)
def Valid (s : Shared P) := Safe P s.banks ∧ ∀k : Fin (rows P).length,Tracked P (entry P k) s.banks

theorem write (s : Banks P) (a : NativeBranchPieces.Piece P) (v : Physical P a)
    (good : Lower (cost P) v) (old : Safe P s) : Safe P (s.write a v) := by
  intro b
  by_cases eq : a=b
  · subst b
    rw [NativeOrdinaryWorldBanks.written]
    exact good
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ eq]
    exact old b

theorem initial : Safe P (NativeOrdinaryWorldBanks.initial P) := by
  intro a x
  rw [NativeOrdinaryWorldBanks.machine]
  simp only [NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared]
  change (NativeBranchDispatch.distance P x:ℝ)≤(NativeSmallBranchMetrics.length P x:ℝ)
  exact_mod_cast (NativeSmallBranchMetrics.brackets P (NativeBranchDispatch.exact P x)).2

theorem offered (z : NativeOrdinaryMailbox.Deposit P) (b : Banks P) (old : Safe P b) :
    Safe P (NativeOrdinaryWorldBanks.offer P z b) := by
  intro a
  by_cases eq : NativeBranchPieces.piece P z.head=a
  · subst a
    rw [NativeOrdinaryWorldBanks.decreased]
    intro x
    simp only [NativeOrdinaryService.offer,NativeColdOffers.machine]
    by_cases same : x=z.head
    · subst x
      have cheap : cost P z.head≤(z.price:ℝ) := by exact_mod_cast (NativeBranchDispatch.exact P z.head).2 _ z.walk
      simp only [WindowExhaustion.update,ite_true]
      exact le_min (old _ _) (cheap.trans ((le_max_right _ _).trans (le_max_right _ _)))
    · simpa [WindowExhaustion.update,same] using old (NativeBranchPieces.piece P z.head) x
  · rw [NativeOrdinaryWorldBanks.apart _ _ _ _ eq]
    exact old a

theorem deposits (xs : List (NativeOrdinaryMailbox.Deposit P)) (b : Banks P) (old : Safe P b) :
    Safe P (xs.foldl (fun b z => NativeOrdinaryWorldBanks.offer P z b) b) := by
  induction xs generalizing b with
  | nil => exact old
  | cons z zs ih => exact ih _ (offered P z b old)

theorem boot : Valid P (NativeOrdinaryDistributedSweep.boot P) :=
  ⟨deposits P _ _ (initial P),fun k => NativeOrdinaryFenceHistory.boot P _ (registered P k)⟩

variable (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r ok
local notation "d" => NativeOrdinaryDistributedSweep.driver P r ok
local notation "area" => NativeOrdinaryWorldBanks.scope P (NativeBranchPieceAccess.region P) r
local notation "fr" => NativeOrdinaryExteriorHistory.frame P r ok
local notation "C" => Fin ((r).2.tail.length+1)
local notation "H" => NativeBranchPieceAccess.height P (r).1

theorem probe (j : Nat) (request : NativeColdIntervals.Range H) (inside : NativeColdIntervals.Within area request)
    (bits : Vector Bool ((r).2.tail.length+1)) (world : Shared P) (prior : Valid P world) :
    Valid P (((d j).probe request bits world).1) := by
  obtain ⟨mask,valid,sealed_⟩ := prior.2 k (r).1
  have slots : (plan).slots=NativeBranchPieceAccess.handles P (r).1 :=
    NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) (r).1
  rw [←slots] at valid
  have low := NativeOrdinaryOuterPrices.preserved P k j request inside bits _ mask valid (sealed_ rfl) (prior.1 (r).1)
  exact ⟨write P world.banks (r).1 _ low prior.1,
    fun l => NativeOrdinaryFenceHistory.probe P (entry P l) r ok j request bits world (prior.2 l)⟩

theorem visit (j : Nat) (i : C) (mem : Memo P r ok) (world : Shared P) (prior : Valid P world) :
    Valid P (((d j).visit i mem world).1) :=
  ⟨deposits P _ _ prior.1,fun l => NativeOrdinaryFenceHistory.visit P (entry P l) r ok j i mem world (prior.2 l)⟩

end UndirectedSSSP.NativeOrdinaryWorldHandles
