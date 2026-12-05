import NativeOrdinaryWorldHandles
import NativeOrdinaryLaunchSeeds
import NativeOrdinaryScopedCalls
import NativeOrdinaryPublishedLabels

/-! An installed resident in the output-producing driver starts at a witnessed price and
retains its physical metric and sample records under every real callback. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryResidentCarry
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryWorldHandles (Valid)
open NativeOrdinaryOriginalBook (Book)
open NativeOrdinaryScopedSweep (Items Ready)
open NativeOrdinaryWorldSweep (Acc)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "r" => entry P k
local notation "ok" => registered P k
local notation "plan" => NativeBranchPieceScan.compile P r ok
local notation "d" => NativeOrdinaryOutputSweep.driver P r ok
local notation "old" => NativeOrdinaryDistributedSweep.driver P r ok
local notation "area" => NativeOrdinaryWorldBanks.scope P (NativeBranchPieceAccess.region P) r
local notation "C" => Fin ((r).2.tail.length+1)
local notation "H" => NativeBranchPieceAccess.height P (r).1
local notation "M" => Memo P r ok
local notation "W" => Shared P × Book P
local notation "fr" => NativeOrdinaryExteriorHistory.frame P r ok

def Held (m_ : M) := NativeOrdinaryTimelyRuns.Valid P r ok m_.1 m_.2.resident
abbrev CacheOK (c : Cache P r ok) := Items area (Held P k) c.items
def WorldOK (w : W) := Valid P w.1

theorem started (j : Nat) (request : NativeColdIntervals.Range H) (bits : Vector Bool ((r).2.tail.length+1))
    (w : W) (inside : NativeColdIntervals.Within area request) (v : WorldOK P w) :
    let out := (d j).probe request bits w
    WorldOK P out.1 ∧ ∀p,out.2.2=some p →
      NativeColdIntervals.Within request ((d j).child.bounds.get p.index) ∧ Held P k ((d j).start p) := by
  refine ⟨NativeOrdinaryWorldHandles.probe P k j request inside bits w.1 v,?_⟩
  intro p hit
  refine ⟨(NativeOrdinaryDistributedProbeLedger.valid P r ok j).1 request bits w.1 p hit,?_⟩
  obtain ⟨mask,bank,fence⟩ := v.2 k (r).1
  have slots : (plan).slots=NativeBranchPieceAccess.handles P (r).1 :=
    NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) (r).1
  rw [←slots] at bank
  obtain ⟨same,paid⟩ := NativeOrdinaryOuterLaunch.selected P k j request inside bits _ mask bank (fence rfl)
    (v.1 (r).1) p hit
  have seed := NativeOrdinaryLaunchSeeds.seed P r ok p.index p.handle p.key same paid
  simpa only [Held,NativeOrdinaryOutputSweep.driver,NativeOrdinaryDistributedSweep.driver,
    NativeOrdinaryOnlineService.direct_at,NativeOrdinaryCallbackRuntime.install,NativeOrdinaryCallbackRuntime.opening] using
    NativeOrdinaryTimelyRuns.initial P r ok p.index p.key seed

theorem advanced (j : Nat) (m_ : M) (w : W) (prior : Held P k m_) :
    NativeOrdinaryTimelyRuns.Valid P r ok m_.1
      (((NativeOrdinaryCallbackRuntime.install P r ok m_.1).call j m_.2 w.1.mail).1.resident) := by
  rw [NativeOrdinaryCallbackRuntime.resumed]
  exact NativeOrdinaryTimelyRuns.step P r ok m_.1 j m_.2.resident _ m_.2.valid prior

theorem served (j : Nat) (i : C) (m_ : M) (w : W) (prior : Held P k m_) (v : WorldOK P w) :
    let out := (d j).visit i m_ w
    WorldOK P out.1 ∧ ∀next,out.2=some next→Held P k next := by
  refine ⟨NativeOrdinaryWorldHandles.visit P k j i m_ w.1 v,?_⟩
  let next := ((NativeOrdinaryCallbackRuntime.install P r ok m_.1).call j m_.2 w.1.mail).1
  have same : ((d j).visit i m_ w).2=(if next.resident.cache.isSome then some (⟨m_.1,next⟩ : M) else none) := by
    simp only [NativeOrdinaryOutputSweep.driver,NativeOrdinaryOnlineService.direct_at,next]
  intro z hz
  rw [same] at hz
  split at hz
  · obtain rfl := Option.some.inj hz
    exact advanced P k j m_ w prior
  · contradiction

theorem observed (j : Nat) (cache : Cache P r ok) (w : W) (available : CacheOK P k cache) (world : WorldOK P w) :
    ∀c∈NativeOrdinaryPublishedLabels.calls P r ok j cache w,Held P k c.memo ∧ WorldOK P c.before :=
  NativeOrdinaryScopedCalls.swept_ (d j) area (Held P k) (Held P k) (WorldOK P) (started P k j)
    (served P k j) cache.items ⟨w,cache.opened,[],0,0,0,0⟩ available ⟨world,by simp [Items]⟩

theorem tick (j : Nat) (cache : Cache P r ok) (w : W) (available : CacheOK P k cache) (world : WorldOK P w) :
    let result := (NativeOrdinaryOutputSweep.compile P r ok).tick j cache w
    CacheOK P k result.1 ∧ WorldOK P result.2 := by
  let acc : Acc W M H (r).2.tail.length := ⟨w,cache.opened,[],0,0,0,0⟩
  let out := NativeOrdinaryWorldSweep.sweep (d j) cache.items acc
  have ready : Ready area (Held P k) (WorldOK P) out :=
    NativeOrdinaryScopedSweep.swept (d j) area (Held P k) (Held P k) (WorldOK P) (started P k j)
      (served P k j) cache.items acc available ⟨world,by simp [acc,Items]⟩
  constructor
  · intro x hx
    exact ready.2 x (List.mem_reverse.mp hx)
  · let banks := out.state.1.banks
    let a := (r).1
    let paid := NativeColdProgram.fee (banks.read a) (1+cache.items.length+out.served+out.reverse.reverse.length)
    have good := ready.1
    exact ⟨NativeOrdinaryWorldHandles.write P banks a paid (good.1 a) good.1,
      fun l => NativeOrdinaryFenceInitialization.write P (entry P l) banks a paid ((good.2 l) a) (good.2 l)⟩

end UndirectedSSSP.NativeOrdinaryResidentCarry
