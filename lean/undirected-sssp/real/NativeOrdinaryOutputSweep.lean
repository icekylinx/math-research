import NativeOrdinaryOriginalBook
import NativeOrdinaryWorldProjection
import NativeOrdinaryWorldEffects

/-! Read all newly committed original labels within the same physical callback
that advances its resident, scatters its mail, and tests its continuation. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOutputSweep
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared Memo Cache PacketCode)
open NativeOrdinaryWorldSweep (Acc Driver)
open NativeOrdinaryOriginalBook (Book)
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "M" => Memo P r saved
local notation "C" => Fin (r.2.tail.length+1)
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "S" => Shared P
local notation "B" => Book P
local notation "old" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "install" => NativeOrdinaryCallbackRuntime.install P r saved

def driver : Nat→Driver (Fin n) (S×B) M H r.2.tail.length :=
  let roster := NativeOrdinaryOnlineService.direct install
  let readers := NativeOrdinaryOnlineService.direct (NativeOrdinaryOriginalReadings.prepare P r saved)
  let push := NativeOrdinaryWorldBanks.offer P
  let call := fun (j : Nat) (_ : C) (m : M) (w : S×B) => by
    let out := (roster m.1).call j m.2 w.1.mail
    let news := (readers m.1) m.2.resident.state.samples out.1.resident.state.samples
    have equal : news=NativeOrdinaryOriginalReadings.readings P r saved m.1 j m.2 w.1.mail := by
      simp only [news,readers,out,roster,NativeOrdinaryOnlineService.direct_at,NativeOrdinaryOriginalReadings.readings]
    let labels := NativeOrdinaryOriginalBook.save P w.2 news (fun z hz =>
      NativeOrdinaryOriginalReadings.attained P r saved m.1 j m.2 w.1.mail z.1 z.2
        (by rw [←equal];exact hz))
    let changed := out.2.2.foldl (fun bins d => push d bins) w.1.banks
    let base : S := ⟨out.2.1,changed,w.1.delivered+out.2.2.length⟩
    let keep := if out.1.resident.cache.isSome then some (⟨m.1,out.1⟩ : M) else none
    exact ((base,labels),keep)
  fun j =>
    let source := old j
    ⟨source.child,fun range flags w =>
      let tested := source.probe range flags w.1
      ((tested.1,w.2),tested.2),source.start,call j⟩

local notation "actual" => driver P r saved
local notation "physical" => NativeOrdinaryWorldProjection.project (M:=M) (h:=H) (k:=r.2.tail.length) (Prod.fst : S×B→S)

theorem received (j : Nat) (i : C) (m : M) (w : S×B) (x : Fin n) (p : ℝ≥0)
    (found : (x,p)∈NativeOrdinaryOriginalReadings.readings P r saved m.1 j m.2 w.1.mail) :
    (((actual j).visit i m w).1.2.labels.get x)≤p := by
  let xs := NativeOrdinaryOriginalReadings.readings P r saved m.1 j m.2 w.1.mail
  have sound : ∀z∈xs,OriginalOutput.OriginalWalk (OriginalSSSP.Graph P.edges) P.source z.1 z.2 :=
    fun z h => NativeOrdinaryOriginalReadings.attained P r saved m.1 j m.2 w.1.mail z.1 z.2 h
  have saved_ := NativeOrdinaryOriginalBook.captured P w.2 xs sound x p found
  simpa only [driver,NativeOrdinaryOnlineService.direct_at,xs,NativeOrdinaryOriginalReadings.readings] using saved_

theorem preserved (j : Nat) (i : C) (m : M) (w : S×B) (x : Fin n) :
    (((actual j).visit i m w).1.2.labels.get x)≤w.2.labels.get x := by
  let xs := NativeOrdinaryOriginalReadings.readings P r saved m.1 j m.2 w.1.mail
  have sound : ∀z∈xs,OriginalOutput.OriginalWalk (OriginalSSSP.Graph P.edges) P.source z.1 z.2 :=
    fun z h => NativeOrdinaryOriginalReadings.attained P r saved m.1 j m.2 w.1.mail z.1 z.2 h
  have saved_ := NativeOrdinaryOriginalBook.preserved P w.2 xs sound x
  simpa only [driver,NativeOrdinaryOnlineService.direct_at,xs,NativeOrdinaryOriginalReadings.readings] using saved_

theorem decreasing (j : Nat) (xs : List (NativeColdOrder.Item M H r.2.tail.length))
    (s : Acc (S×B) M H r.2.tail.length) (x : Fin n) :
    (NativeOrdinaryWorldSweep.sweep (actual j) xs s).state.2.labels.get x≤s.state.2.labels.get x :=
  NativeOrdinaryWorldEffects.swept (actual j) (fun a b => b.2.labels.get x≤a.2.labels.get x)
    (fun _ => le_rfl) (fun f g => g.trans f) (fun _ _ _ => le_rfl) (fun i m w => preserved P r saved j i m w x) xs s

theorem projected (j : Nat) (xs : List (NativeColdOrder.Item M H r.2.tail.length))
    (s : Acc (S×B) M H r.2.tail.length) :
    physical (NativeOrdinaryWorldSweep.sweep (actual j) xs s)=
      NativeOrdinaryWorldSweep.sweep (old j) xs (physical s) :=
  NativeOrdinaryWorldProjection.swept (actual j) Prod.fst (old j).probe (old j).visit
    (fun _ _ _ => rfl) xs s (fun _ _ => rfl)

def finish (cache : Cache P r saved) (done_ : Acc S M H r.2.tail.length) : Cache P r saved×S :=
  let kept := done_.reverse.reverse
  let result : Cache P r saved :=
    ⟨done_.opened,kept,cache.probes+done_.probes,cache.starts+done_.starts,cache.visits+done_.served⟩
  let bins := done_.state.banks
  let paid := NativeColdProgram.fee (bins.read r.1) (1+cache.items.length+done_.served+kept.length)
  (result,{done_.state with banks:=bins.write r.1 paid})

def compile : PacketCode (Cache P r saved) (S×B) :=
  let d := actual
  let tick := fun (j : Nat) (cache : Cache P r saved) (w : S×B) =>
    let out := NativeOrdinaryWorldSweep.sweep (d j) cache.items ⟨w,cache.opened,[],0,0,0,0⟩
    let base := finish P r saved cache (physical out)
    (base.1,(base.2,out.state.2))
  ⟨NativeBranchPieceScan.fresh (NativeBranchPieceScan.compile P r saved) M,tick⟩

theorem tick (j : Nat) (cache : Cache P r saved) (w : S×B) :
    let out := (compile P r saved).tick j cache w
    (out.1,out.2.1)=(NativeOrdinaryDistributedSweep.compile P r saved).tick j cache w.1 := by
  let initial : Acc (S×B) M H r.2.tail.length := ⟨w,cache.opened,[],0,0,0,0⟩
  exact congrArg (finish P r saved cache) (projected P r saved j cache.items initial)

end UndirectedSSSP.NativeOrdinaryOutputSweep
