import NativeOrdinaryWorldCallBudget
import NativeOrdinaryDistributedCalls
import NativeOrdinaryDistributedProbeLedger

/-! A packet ticket can debit a child at most once. Its old hot memo and
its old vacant opening bit cannot both supply credit for the same visit.
The statement counts the actual shared-world callbacks, including calls
which retire immediately. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedCallBounds
open scoped BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Memo Shared Cache)
open NativeOrdinaryWorldFunding (Funds pending unused)
open NativeOrdinaryDistributedAgenda (entry registered plans offsets Runtime)
open NativeOrdinaryWorldSweep (Acc)
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "C" => Fin (r.2.tail.length+1)
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "task" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "M" => Memo P r saved

variable (weight : Fin (r.2.tail.length+1)→Nat)
local notation "value_" => fun mem : M => weight mem.1

def credit (cache : Cache P r saved) := unused weight cache.opened+pending value_ cache.items

private theorem funded (j : Nat) : Funds (d j) (fun _ => 0) weight value_ := by
  constructor
  · intros;rfl
  · intro pivot;exact le_rfl
  · intro i mem world
    let resident := ((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) mem.1).call j mem.2 world.mail).1
    change 0+((if resident.resident.cache.isSome then some (⟨mem.1,resident⟩ : M) else none).map value_).getD 0≤0+weight mem.1
    split
    · exact le_rfl
    · exact Nat.zero_le _

theorem tick (j : Nat) (old : Cache P r saved) (world : Shared P) :
    credit P r saved weight (((task).tick j old world).1)≤credit P r saved weight old ∧
    NativeOrdinaryWorldCallBudget.bill value_ (NativeOrdinaryDistributedCalls.calls P r saved j old world)≤credit P r saved weight old := by
  let start : Acc (Shared P) M (NativeBranchPieceAccess.height P r.1) r.2.tail.length := ⟨world,old.opened,[],0,0,0,0⟩
  let stop := NativeOrdinaryWorldSweep.sweep (d j) old.items start
  have stable := NativeOrdinaryWorldFunding.swept (d j) (fun _ => 0) weight value_
    (NativeOrdinaryDistributedProbeLedger.valid P r saved j) (funded P r saved weight j) old.items start
  have called := NativeOrdinaryWorldCallBudget.sweep (d j) value_ weight
    (NativeOrdinaryDistributedProbeLedger.valid P r saved j) (fun p => rfl) old.items start
  change 0+unused weight stop.opened+pending value_ stop.reverse≤0+unused weight old.opened+0+pending value_ old.items at stable
  change NativeOrdinaryWorldCallBudget.bill value_ (NativeOrdinaryDistributedCalls.calls P r saved j old world)+unused weight stop.opened=
    pending value_ old.items+unused weight old.opened at called
  change unused weight stop.opened+pending value_ stop.reverse.reverse≤unused weight old.opened+pending value_ old.items ∧
    _≤unused weight old.opened+pending value_ old.items
  have kept : pending value_ stop.reverse.reverse=pending value_ stop.reverse := by simp [pending,List.map_reverse,List.sum_reverse]
  rw [kept]
  omega

local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "init_" => NativeOrdinaryDistributedAgenda.initial P (plans P)

private def Budget (s : Runtime P) := ∀k : I,∀prices,credit P (entry P k) (registered P k) prices (s.caches.read k)≤∑i,prices i

private theorem boot : Budget P init_ := by
  intro k prices
  have page : (init_).caches.read k=((plans P).read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
  have built : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
  rw [page,built]
  change unused prices (Vector.replicate _ false)+0≤∑i,prices i
  simp [unused]

private theorem advance (s : Runtime P) (ok : Budget P s) (a : A) (t : Nat) : Budget P (visit_ a t s) := by
  intro k prices
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  · rename_i inRange
    let i : I := ⟨t,inRange⟩
    by_cases same : i=k
    · obtain rfl := same
      have updated := NativeOrdinaryWorldBanks.written s.caches i
        (((plans P).read i).tick (a.val-(offsets P).get i) (s.caches.read i) s.shared).1
      have built : (plans P).read i=NativeOrdinaryDistributedSweep.compile P (entry P i) (registered P i) := NativeOrdinaryWorldBanks.prepared _ i
      dsimp only
      rw [updated,built]
      exact (tick P (entry P i) (registered P i) prices _ _ _).1.trans (ok i prices)
    · dsimp only
      rw [NativeOrdinaryWorldBanks.other _ i k _ same]
      exact ok k prices
  · exact ok k prices

theorem prefix_ (xs : List (A×Nat)) : Budget P (NativeOrdinaryDistributedHistory.execute P xs) := by
  have maintained (ys : List (A×Nat)) (s : Runtime P) (ok : Budget P s) :
      Budget P (ys.foldl (fun u z => visit_ z.1 z.2 u) s) := by
    induction ys generalizing s with
    | nil => exact ok
    | cons a ys ih => exact ih _ (advance P s ok _ _)
  exact maintained xs init_ (boot P)

theorem once (xs : List (A×Nat)) (a : A) (k : I) (child : Fin ((entry P k).2.tail.length+1)) :
    let state := NativeOrdinaryDistributedHistory.execute P xs
    let calls := NativeOrdinaryDistributedCalls.calls P (entry P k) (registered P k) (a.val-(offsets P).get k) (state.caches.read k) state.shared
    (calls.map fun c => if c.memo.1=child then 1 else 0).sum≤1 := by
  let prices := fun i : Fin ((entry P k).2.tail.length+1) => if i=child then 1 else 0
  let st := NativeOrdinaryDistributedHistory.execute P xs
  have one := (tick P (entry P k) (registered P k) prices (a.val-(offsets P).get k) (st.caches.read k) st.shared).2
  have limit := prefix_ P xs k prices
  have total : (∑i,prices i)=1 := by classical simp [prices]
  exact (one.trans limit).trans_eq total

end UndirectedSSSP.NativeOrdinaryDistributedCallBounds
