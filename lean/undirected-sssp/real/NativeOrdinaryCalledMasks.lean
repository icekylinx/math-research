import NativeOrdinaryStickyMasks
import NativeOrdinaryRetirementOrder

/-! A physical callback spends its atom's sole opening credit. Its bit is therefore set at the end of the calling ticket and at every future position in the real schedule. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryCalledMasks
open scoped BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryDistributedSweep (Memo Cache Shared)
open NativeOrdinaryOriginalBook (Book)
open NativeOrdinaryPublishedLabels (calls prefix_)
open NativeOrdinaryWorldFunding (unused)
open NativeOrdinaryWorldCallBudget (bill)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h) (k : Fin (rows P).length)
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "r" => entry P k
local notation "known" => registered P k
local notation "M" => Memo P r known
local notation "C" => Fin (r.2.tail.length+1)
local notation "W" => Shared P × Book P
local notation "E" => NativeOrdinaryWorldCalls.Call W M r.2.tail.length
local notation "tasks" => NativeOrdinaryOutputAgenda.plans P
local notation "op" => NativeOrdinaryOutputSweep.compile P r known
local notation "go" => NativeOrdinaryOutputAgenda.visit P tasks (offsets P)
local notation "j" => fun (a : A) => a.val-(offsets P).get k

theorem bit (past : List (A×Nat)) (a : A) (c : E)
    (actual : c∈calls P r known (j a) ((prefix_ P past).caches.read k) (prefix_ P past).shared) :
    (((op).tick (j a) ((prefix_ P past).caches.read k) (prefix_ P past).shared).1.opened).get c.memo.1=true := by
  let i := c.memo.1
  let rate := fun child : C => if child=i then 1 else 0
  let st := prefix_ P past
  let cache := st.caches.read k
  let log := calls P r known (j a) cache st.shared
  let bits := ((op).tick (j a) cache st.shared).1.opened
  have charged := (NativeOrdinaryAtomRetirements.ledger P k i (j a) cache st.shared).1
  have cap := NativeOrdinaryDistributedCallBounds.prefix_ P past k rate
  rw [←NativeOrdinaryRetirementOrder.prefix P past] at cap
  have total : (∑x : C,rate x)=1 := by classical simp [rate]
  change NativeOrdinaryDistributedCallBounds.credit P r known rate cache≤_ at cap
  rw [total] at cap
  have spent : 1≤bill (fun m : M => rate m.1) log := by
    have mem := List.mem_map_of_mem (f:=fun e : E => rate e.memo.1) actual
    have one : rate c.memo.1=1 := if_pos rfl
    rw [one] at mem
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) 1 mem
  change bits.get i=true
  cases eq : bits.get i with
  | true => rfl
  | false =>
    have left : 1≤unused rate bits := by
      have term := Finset.single_le_sum (s:=Finset.univ) (f:=fun x : C => if bits.get x then 0 else rate x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have one : (if bits.get i then 0 else rate i)=1 := by simp [eq,rate]
      rw [one] at term
      exact term
    change bill (fun m : M => rate m.1) log+unused rate bits=NativeOrdinaryDistributedCallBounds.credit P r known rate cache at charged
    omega

theorem holds (past middle : List (A×Nat)) (a : A) (c : E)
    (actual : c∈calls P r known (j a) ((prefix_ P past).caches.read k) (prefix_ P past).shared) :
    ((prefix_ P (past++(a,k.val)::middle)).caches.read k).opened.get c.memo.1=true := by
  let base := go a k.val (prefix_ P past)
  have opened : (base.caches.read k).opened.get c.memo.1=true := by
    dsimp only [base,NativeOrdinaryOutputAgenda.visit]
    rw [dif_pos k.isLt,NativeOrdinaryWorldBanks.written,show (tasks).read k=op from NativeOrdinaryWorldBanks.prepared _ k]
    exact bit P k past a c actual
  have after_ := NativeOrdinaryStickyMasks.later P k middle base c.memo.1 opened
  simpa only [base,prefix_,List.foldl_append,List.foldl_cons] using after_

end UndirectedSSSP.NativeOrdinaryCalledMasks
