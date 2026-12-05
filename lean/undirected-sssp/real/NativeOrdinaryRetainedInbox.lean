import NativeOrdinaryResidentCarry
import NativeOrdinaryRetiredArchive

/-! Each ticket prefix carries the actual keyed packet caches into the output agenda.
In particular every observed returning child has the metric and sample records of that same execution. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryRetainedInbox
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryOutputAgenda (Runtime plans initial visit)
open NativeOrdinaryResidentCarry (WorldOK CacheOK Held)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1100000
variable {n m h : Nat} (P : Input n m h)
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "st" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "one" => visit P (plans P) (offsets P)

def Valid (s : Runtime P) := WorldOK P s.shared ∧ ∀k : I,CacheOK P k (s.caches.read k)

theorem boot : Valid P (initial P (plans P)) := by
  refine ⟨NativeOrdinaryWorldHandles.boot P,?_⟩
  intro k
  change CacheOK P k ((NativeOrdinaryWorldBanks.pages _).read k)
  rw [NativeOrdinaryWorldBanks.prepared]
  change CacheOK P k (((NativeOrdinaryWorldBanks.pages _).read k).fresh)
  rw [NativeOrdinaryWorldBanks.prepared]
  intro x hx
  change x∈[NativeColdOrder.Item.cold (NativeBranchPieceScan.compile P (entry P k) (registered P k)).range] at hx
  obtain rfl := List.mem_singleton.mp hx
  rw [←NativeOrdinarySlotOwners.span P k]
  exact ⟨le_rfl,le_rfl⟩

theorem ticket (a : A) (t : Nat) (s : Runtime P) (old : Valid P s) : Valid P (one a t s) := by
  unfold NativeOrdinaryOutputAgenda.visit
  split
  next live =>
    let k : I := ⟨t,live⟩
    let j := a.val-(offsets P).get k
    let op := NativeOrdinaryOutputSweep.compile P (entry P k) (registered P k)
    have code : (plans P).read k=op := NativeOrdinaryWorldBanks.prepared _ k
    have after_ := NativeOrdinaryResidentCarry.tick P k j (s.caches.read k) s.shared (old.2 k) old.1
    dsimp only
    rw [code]
    refine ⟨after_.2,?_⟩
    intro l
    change CacheOK P l ((s.caches.write k (op.tick j (s.caches.read k) s.shared).1).read l)
    by_cases eq : k=l
    · subst l
      rw [NativeOrdinaryWorldBanks.written]
      exact after_.1
    · rw [NativeOrdinaryWorldBanks.other _ _ _ _ eq]
      exact old.2 l
  next => exact old

theorem current (past : List (A×Nat)) : Valid P (st past) := by
  induction past using List.reverseRecOn with
  | nil => exact boot P
  | append_singleton prev z ih =>
    simpa only [NativeOrdinaryPublishedLabels.prefix_,List.foldl_append,List.foldl_cons,List.foldl_nil] using
      ticket P z.1 z.2 (st prev) ih

theorem callback (past : List (A×Nat)) (a : A) (k : I)
    (c : NativeOrdinaryWorldCalls.Call (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
      (NativeOrdinaryDistributedSweep.Memo P (entry P k) (registered P k)) (entry P k).2.tail.length)
    (called : c∈NativeOrdinaryPublishedLabels.calls P (entry P k) (registered P k)
      (a.val-(offsets P).get k) ((st past).caches.read k) (st past).shared) :
    NativeOrdinaryTimelyRuns.Valid P (entry P k) (registered P k) c.memo.1
      (((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call
        (a.val-(offsets P).get k) c.memo.2 c.before.1.mail).1.resident) := by
  let j := a.val-(offsets P).get k
  have cur := current P past
  have before := NativeOrdinaryResidentCarry.observed P k j ((st past).caches.read k) (st past).shared
    (cur.2 k) cur.1 c called
  exact NativeOrdinaryResidentCarry.advanced P k j c.memo c.before before.1

theorem archive (k : I) (i : Fin ((entry P k).2.tail.length+1)) (book : NativeOrdinaryRetiredArchive.Archive P k i) :
    NativeOrdinaryTimelyRuns.Valid P (entry P k) (registered P k) i book.resident := by
  obtain ⟨past,a,rest,_,c,called,idx,same⟩ := book.observed
  subst i
  rw [←eq_of_heq same]
  exact callback P past a k c called

end UndirectedSSSP.NativeOrdinaryRetainedInbox
